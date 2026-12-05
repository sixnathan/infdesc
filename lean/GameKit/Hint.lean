import Lean.Elab.Tactic.Basic
import Lean.Elab.Command
import Lean.Meta.AbstractMVars
import Lean.Server.InfoUtils
import Lean.Util.Sorry
import GameKit.Rules

/-!
Hints.

`hint` steps inside a level's sample solution mark the goal states where a player should see a
hint:

    hint "Use `constructor` to split the goal."
    hint (hidden := true) "Try `exact {hp}`."

`{name}` in a hint's text names a hypothesis of the sample solution's goal; it is replaced by the
name of the player's matching hypothesis.

In an ordinary proof `hint` does nothing. The browser's level document wraps the sample solution
in `#game_reference`, followed by the player's theorem with the same name, binders and statement:

    #game_reference
    theorem foo (p q : Prop) (hp : p) : p ∨ q := by
      hint "..."
      left
      exact hp

    theorem foo (p q : Prop) (hp : p) : p ∨ q := by
      <player's proof>

`#game_reference` elaborates the sample solution (synchronously), records at every `hint` the main
goal (its local context and target, abstracted, remembering which variables are the theorem's
binders), then throws the declaration away again, so that the player cannot use it, and keeps only
the recorded patterns, in an environment extension keyed by the theorem's name. Living in the
environment, they survive Lean's incremental reuse of the `#game_reference` command's snapshot
while the player edits the proof below.

A linter on the player's theorem then walks its info trees and logs one info message per proof
step, at that step's syntax:

    [hints] [{"id":0,"hidden":false,"text":"..."}, ...]

listing the hints whose pattern matches the step's goal (`[]` if none, or if no goal is left):
- at the `by` token: the initial goal;
- after each tactic: the main goal after it (on the tactic's range);
- at the start of each tactic block (`| zero => ...`, `case h => ...`, `· ...`, a nested `by`):
  its first goal, on an empty range where the block starts.
Of several reports that end at the same position (a bullet `· tac` and its last tactic `tac`),
only the outermost is kept, because its goal is the one that holds after that point. To show the
hints for the cursor position, the client takes the `[hints]` message with the greatest end
position at or before the cursor (for a step-by-step view: the message of each step). The
messages are tagged `trace`, so they are kept even when the command has a parse error.

A hint pattern matches a player goal when
- every theorem binder of the pattern is still a variable of the player's goal (if the player's
  proof consumed it, e.g. by `induction`, while the sample solution had not, it is a different
  situation);
- with those binders instantiated by the player's variables, every other variable of the pattern a
  fresh metavariable, and each metavariable of the sample solution's goal (e.g. `?b` after
  `apply le_trans`) a fresh metavariable that must end up a metavariable of the player's goal,
  the targets are definitionally equal at reducible transparency;
- each remaining pattern hypothesis can be assigned a distinct player hypothesis of a
  definitionally equal type (with backtracking). The player may have more hypotheses than the
  pattern (lean4game's non-strict hints).

Finally, if the player's theorem elaborated with no error and its proof contains no `sorry`, the
linter logs the info message `[solved]` at the theorem's name.
-/

namespace GameKit
open Lean Elab Meta Command

structure HintPattern where
  id : Nat
  text : String
  hidden : Bool
  /-- One entry per variable of the pattern's telescope: which theorem binder it is, if any. -/
  binders : Array (Option Nat)
  /-- The user names of the pattern's variables, for `{name}` in the text. -/
  names : Array Name
  /-- How many variables follow those of `binders`: the goal's metavariables. -/
  holes : Nat
  /-- `∀ (variables of the goal) (holes), target` (level metavariables abstracted). -/
  pattern : AbstractMVarsResult
  deriving Inhabited

structure LevelHints where
  numBinders : Nat
  hints : Array HintPattern
  deriving Inhabited

initialize hintsExt : EnvExtension (NameMap LevelHints) ← registerEnvExtension (pure {})

/-- Set only while `#game_reference` elaborates its sample solution. -/
structure Recording where
  binders : Array FVarId := #[]
  hints : Array HintPattern := #[]

initialize recordingRef : IO.Ref (Option Recording) ← IO.mkRef none

syntax (name := hintTac) "hint" (" (" &"hidden" " := " (&"true" <|> &"false") ")")? (ppSpace str)+ : tactic

/-- Internal: marks the start of a `#game_reference` proof, where the goal's variables are exactly
the theorem's binders. -/
syntax (name := referenceStart) "game_reference_start" : tactic

syntax (name := gameReference) "#game_reference " Lean.Parser.Command.declaration : command

partial def containsAtom (s : String) : Syntax → Bool
  | .atom _ v => v == s
  | .node _ _ args => args.any (containsAtom s)
  | _ => false

def userFVars (lctx : LocalContext) : Array LocalDecl :=
  lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d

open Tactic in
@[tactic referenceStart] def evalReferenceStart : Tactic := fun _ => do
  let g ← getMainGoal
  let fvs := (userFVars (← g.getDecl).lctx).map (·.fvarId)
  recordingRef.modify (·.map ({ · with binders := fvs }))

def replaceHoles (ms : Array MVarId) (holes : Array Expr) (e : Expr) : Expr :=
  e.replace fun
    | .mvar m => (ms.idxOf? m).bind (holes[·]?)
    | _ => none

/-- Runs `k` with a local variable in place of each of `ms`. -/
partial def withHoles (ms : Array MVarId) (i : Nat) (holes : Array Expr)
    (k : Array Expr → MetaM α) : MetaM α := do
  if h : i < ms.size then
    let ty := replaceHoles ms holes (← instantiateMVars (← ms[i].getType))
    withLocalDeclD `hole ty fun x => withHoles ms (i + 1) (holes.push x) k
  else k holes

open Tactic in
@[tactic hintTac] def evalHint : Tactic := fun stx => do
  record stx
  -- Replace the main goal by an identical copy, so that style linters (Mathlib's "unused
  -- tactic") do not report `hint` as doing nothing.
  if let g :: gs ← getUnsolvedGoals then
    let g' ← g.withContext do mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    g.assign g'
    setGoals (g'.mvarId! :: gs)
where record (stx : Syntax) : TacticM Unit := do
  let some recording ← recordingRef.get | return
  let hidden := containsAtom "true" stx[1]
  let text := " ".intercalate (stx[2].getArgs.map (·.isStrLit?.getD "")).toList
  let some g := (← getUnsolvedGoals).head? | return
  let (decls, holes, pattern) ← g.withContext do
    let mctx ← getMCtx
    let decl ← g.getDecl
    let decls := userFVars decl.lctx
    let target ← instantiateMVars decl.type
    -- The target's metavariables (e.g. `?b` after `apply le_trans`) become extra variables after
    -- the goal's own, matched by unification only.
    let ms ← getMVars target
    let r ← withHoles ms 0 #[] fun holes => do
      let tgt := replaceHoles ms holes target
      abstractMVars (← mkForallFVars (decls.map (·.toExpr) ++ holes) tgt (usedLetOnly := false))
    setMCtx mctx
    pure (decls, ms.size, r)
  let binders := decls.map fun d => recording.binders.idxOf? d.fvarId
  let h : HintPattern := {
    id := recording.hints.size, text, hidden, binders, holes, pattern
    names := decls.map (·.userName) }
  recordingRef.set (some { recording with hints := recording.hints.push h })

/-- The `theorem` inside a `declaration`, its `declId`, and its full name. -/
def theoremName? (decl : Syntax) : CommandElabM (Option (Syntax × Name)) := do
  unless decl.isOfKind ``Lean.Parser.Command.declaration do return none
  let thm := decl[1]
  unless thm.isOfKind ``Lean.Parser.Command.theorem do return none
  let declId := thm[1]
  return some (declId, (← getCurrNamespace) ++ declId[0].getId)

@[command_elab gameReference] def elabGameReference : CommandElab := fun stx => do
  let decl := stx[1]
  let some (_, name) ← theoremName? decl
    | throwErrorAt decl "`#game_reference` expects a theorem"
  let thm := decl[1]
  let declVal := thm[3]
  let body := declVal[1]
  unless declVal.isOfKind ``Lean.Parser.Command.declValSimple && body.isOfKind ``Lean.Parser.Term.byTactic do
    throwErrorAt decl "`#game_reference` expects a proof `by ...`"
  let seq : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨body[1]⟩
  let body' ← `(by game_reference_start; ($seq))
  let decl' : TSyntax `command := ⟨decl.setArg 1 (thm.setArg 3 (declVal.setArg 1 body'))⟩
  let env ← getEnv
  recordingRef.set (some {})
  let recording ← try
      -- No info trees: nothing should hover, lint or report on the hidden sample solution.
      withoutCommandIncrementality true <| withEnableInfoTree false do
        elabCommand (← `(command| set_option Elab.async false in $decl'))
      pure ((← recordingRef.get).getD {})
    finally
      recordingRef.set none
  -- Forget the sample solution itself; keep only its hints.
  setEnv env
  modifyEnv (hintsExt.modifyState · (·.insert name {
    numBinders := recording.binders.size, hints := recording.hints }))

/-- `#game_provided axiom foo ... : ...` declares a theorem proved by an earlier level. If the
declaration does not elaborate here (it needs a definition this level does not have), it is
skipped silently. -/
syntax (name := gameProvided) "#game_provided " Lean.Parser.Command.declaration : command

@[command_elab gameProvided] def elabGameProvided : CommandElab := fun stx => do
  let saved ← get
  withoutCommandIncrementality true <| withEnableInfoTree false do
    elabCommand stx[1]
  if (← get).messages.hasErrors then
    set saved

/-- Replaces `{n}` by `names n` where defined. -/
def substNames (text : String) (names : Name → Option String) : String := Id.run do
  let parts := text.splitOn "{"
  let mut out := parts.head!
  for p in parts.tail do
    match p.splitOn "}" with
    | n :: rest@(_ :: _) =>
      match names n.toName with
      | some s => out := out ++ s ++ "}".intercalate rest
      | none => out := out ++ "{" ++ p
    | _ => out := out ++ "{" ++ p
  return out

/-- Assigns each still-unassigned pattern variable in `extras` a distinct player hypothesis. -/
partial def assignHyps (extras : List Expr) (cands : Array LocalDecl) (used : FVarIdSet) :
    MetaM Bool := do
  match extras with
  | [] => return true
  | m :: rest =>
    let v ← instantiateMVars m
    unless v.isMVar do return ← assignHyps rest cands (if let .fvar f := v then used.insert f else used)
    let ty ← instantiateMVars (← inferType m)
    for d in cands do
      if used.contains d.fvarId then continue
      let s ← saveState
      if (← isDefEq ty d.type) && (← isDefEq m d.toExpr) then
        if ← assignHyps rest cands (used.insert d.fvarId) then return true
      s.restore
    return false

def displayName (n : Name) : String :=
  if n.hasMacroScopes then n.eraseMacroScopes.toString ++ "✝" else n.toString

/-- If `p` matches goal `g`, the hint's text for the player (with names substituted). -/
def matchHint (p : HintPattern) (binders : Array FVarId) (g : MVarId) : MetaM (Option String) :=
  g.withContext do
  let lctx ← getLCtx
  let target ← instantiateMVars (← g.getType)
  withNewMCtxDepth <| withReducible do
    let (_, _, e0) ← openAbstractMVarsResult p.pattern
    let mut e := e0
    let mut vals : Array Expr := #[]
    let mut extras : Array Expr := #[]
    for b in p.binders do
      let (ty, body) ← match e with
        | .forallE _ ty body _ => pure (ty, body)
        | .letE _ ty _ body _ => pure (ty, body)
        | _ => return none
      let ty := ty.instantiateRev vals
      let v ← match b.bind (binders[·]?) with
        | some fv =>
          -- The player's proof consumed this binder (`induction`, `cases`, `subst`, ...) where
          -- the sample solution had not: a different situation.
          if lctx.contains fv then pure (mkFVar fv) else return none
        | none => if b.isSome then return none else mkFreshExprMVar ty
      if b.isNone || !v.isFVar then extras := extras.push v
      vals := vals.push v
      e := body
    for _ in [:p.holes] do
      let .forallE _ ty body _ := e | return none
      vals := vals.push (← mkFreshExprMVar (ty.instantiateRev vals))
      e := body
    let pTarget := e.instantiateRev vals
    unless ← isDefEq pTarget target do return none
    -- A hole (a metavariable of the sample solution's goal) only matches a metavariable.
    for v in vals[p.binders.size:] do
      unless (← instantiateMVars v).getAppFn.isMVar do return none
    let bound := binders.foldl (fun s f => s.insert f) ({} : FVarIdSet)
    let cands := (userFVars lctx).filter (!bound.contains ·.fvarId)
    unless ← assignHyps extras.toList cands {} do return none
    let mut names : NameMap String := {}
    for n in p.names, v in vals do
      if let .fvar f ← instantiateMVars v then
        if let some d := lctx.find? f then
          unless n.isAnonymous do names := names.insert n (displayName d.userName)
    return some (substNames p.text names.find?)

def hintsJson (hints : Array (HintPattern × String)) : String :=
  (Json.arr <| hints.map fun (p, text) =>
    Json.mkObj [("id", p.id), ("hidden", p.hidden), ("text", text)]).compress

def structuralKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Tactic.tacticSeq, ``Lean.Parser.Tactic.tacticSeq1Indented,
   ``Lean.Parser.Tactic.tacticSeqBracketed, ``Lean.Parser.Term.byTactic, nullKind]

partial def findByTactic? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Lean.Parser.Term.byTactic then some stx
  else stx.getArgs.findSome? findByTactic?

def hintLinter : Linter where
  name := `GameKit.hints
  run stx := do
    let some (declId, name) ← theoremName? stx | return
    let some level := (hintsExt.getState (← getEnv)).find? name | return
    let mut steps : Array (ContextInfo × TacticInfo) := #[]
    for tree in ← getInfoTrees do
      steps := tree.foldInfo (init := steps) fun ci info acc =>
        match info with
        | .ofTacticInfo ti => acc.push (ci, ti)
        | _ => acc
    if let some (ci0, ti0) := steps[0]? then
      if let some g0 := ti0.goalsBefore.head? then
        let binders := match ti0.mctxBefore.findDecl? g0 with
          | some d => (userFVars d.lctx).map LocalDecl.fvarId
          | none => #[]
        let binders := if binders.size ≥ level.numBinders then binders.extract 0 level.numBinders else #[]
        let report (ci : ContextInfo) (mctx : MetavarContext) (goal? : Option MVarId) (ref : Syntax) :
            CommandElabM Unit := do
          let found ← match goal? with
            | none => pure #[]
            | some g => liftM (m := IO) <| ({ ci with mctx } : ContextInfo).runMetaM {} do
              level.hints.filterMapM fun p => do
                try return (← matchHint p binders g).map (p, ·)
                catch _ => return none
          -- Tagged `trace` so that the message survives when the command has a parse error
          -- (Lean then drops other elaboration messages, see `elabCommandTopLevel`): the player is
          -- usually in the middle of typing, and the hints of the steps before stay useful.
          logAt ref (.tagged `trace m!"[hints] {hintsJson found}") .information
        -- Candidate reports: (start, stop, context, mctx, goal, ref).
        let mut cands : Array (String.Pos.Raw × String.Pos.Raw × ContextInfo × MetavarContext ×
          Option MVarId × Syntax) := #[]
        -- The initial goal, at `by`.
        if let some byStx := findByTactic? stx then
          if let some r := byStx[0].getRange? then
            cands := cands.push (r.start, r.stop, ci0, ti0.mctxBefore, some g0, byStx[0])
        for (ci, ti) in steps do
          if ti.stx.isOfKind ``Lean.Parser.Tactic.tacticSeq then
            -- The goal at the start of a tactic block (`| zero => ...`, `case h => ...`, nested
            -- `by`), reported on an empty range where the block starts.
            if let some p := ti.stx.getPos? (canonicalOnly := true) then
              let ref := Syntax.atom (.synthetic p p) ""
              cands := cands.push (p, p, ci, ti.mctxBefore, ti.goalsBefore.head?, ref)
            continue
          if ti.stx.isAtom || structuralKinds.contains ti.stx.getKind then continue
          let some r := ti.stx.getRange? (canonicalOnly := true) | continue
          cands := cands.push (r.start, r.stop, ci, ti.mctxAfter, ti.goalsAfter.head?, ti.stx)
        -- Of the reports ending at one position, the outermost (earliest start; first if tied).
        let mut byEnd : Std.HashMap String.Pos.Raw Nat := {}
        for h : i in [:cands.size] do
          let c := cands[i]
          match byEnd[c.2.1]? with
          | some j => if cands[j]?.any (c.1 < ·.1) then byEnd := byEnd.insert c.2.1 i
          | none => byEnd := byEnd.insert c.2.1 i
        let chosen := byEnd.toArray.qsort (fun a b => a.1 < b.1)
        for (_, i) in chosen do
          let some (_, _, ci, mctx, goal?, ref) := cands[i]? | continue
          report ci mctx goal? ref
    -- Solved: no parse error, no error in this command and no `sorry` in the proof.
    unless stx.hasMissing || (← get).messages.hasErrors do
      if let some info := (← getEnv).find? name then
        if let some v := info.value? (allowOpaque := true) then
          unless v.hasSorry || info.type.hasSorry do
            logInfoAt declId m!"[solved]"

initialize addLinter hintLinter

end GameKit
