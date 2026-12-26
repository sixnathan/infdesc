import Lean.Elab.Tactic.Basic
import Lean.Elab.Command
import Lean.Meta.AbstractMVars
import Lean.Server.InfoUtils
import Lean.Util.Sorry
import Mathlib.Tactic.Linter.UnusedTactic
import Batteries.Linter.UnreachableTactic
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
Steps that end at the same position (a bullet `· tac` and its last tactic `tac`) are placed the
way Lean's goal view (`InfoTree.goalsAt?`) shows them: at that position the innermost (at the end of
a finished bullet: no goals); on each later line before the next token, from column 0 the
outermost (the goal after the bullet), and from the column where an inner step starts, that step,
as empty ranges. To show the hints for the cursor position, the client takes the `[hints]` message
with the greatest end position at or before the cursor (for a step-by-step view: at the position
it asks for the step's goals). At most one message ends at any position. The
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

/- `hint` leaves the goals as they are, on purpose: Mathlib's unused-tactic linter should not
report it (registered persistently, so it holds in every file that imports GameKit). -/
#allow_unused_tactic! GameKit.hintTac GameKit.referenceStart

/- The sample solution of `#game_reference` is elaborated without info trees, so Mathlib's
unused-tactic and Batteries' unreachable-tactic linters would report every tactic in it. -/
initialize
  Mathlib.Linter.UnusedTactic.addIgnoreTacticKind ``gameReference
  Batteries.Linter.UnreachableTactic.addIgnoreTacticKind ``gameReference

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

/-- Like `assignHyps`, but every complete assignment is tried against `k` (backtracking when `k`
fails). -/
partial def assignHypsThen (extras : List Expr) (cands : Array LocalDecl) (used : FVarIdSet)
    (k : MetaM Bool) : MetaM Bool := do
  match extras with
  | [] => k
  | m :: rest =>
    let v ← instantiateMVars m
    unless v.isMVar do
      return ← assignHypsThen rest cands (if let .fvar f := v then used.insert f else used) k
    let ty ← instantiateMVars (← inferType m)
    for d in cands do
      if used.contains d.fvarId then continue
      let s ← saveState
      if (← isDefEq ty d.type) && (← isDefEq m d.toExpr) then
        if ← assignHypsThen rest cands (used.insert d.fvarId) k then return true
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
    let bound := binders.foldl (fun s f => s.insert f) ({} : FVarIdSet)
    let cands := (userFVars lctx).filter (!bound.contains ·.fvarId)
    -- A hole (a metavariable of the sample solution's goal) only matches a metavariable.
    let holesOk : MetaM Bool := vals[p.binders.size:].allM fun v =>
      return (← instantiateMVars v).getAppFn.isMVar
    let s0 ← saveState
    let direct ← (do
      unless ← isDefEq pTarget target do return false
      unless ← holesOk do return false
      assignHyps extras.toList cands {})
    unless direct do
      -- The target applies a pattern variable to terms that are not bound variables
      -- (`?a (i + k)`, after `intro a`), which unification cannot solve: give the variables the
      -- player's hypotheses first, then compare the targets.
      s0.restore
      unless ← assignHypsThen extras.toList cands {}
          (do return (← isDefEq pTarget target) && (← holesOk)) do return none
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

/-- A proof state whose hints are reported at `ref`. -/
structure Report where
  ci : ContextInfo
  mctx : MetavarContext
  goal? : Option MVarId
  ref : Syntax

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
        let text ← getFileMap
        -- Reports, each with the position it ends at (where the client starts using it) and the
        -- order it was made in (of two at one position, the later one is kept).
        let mut out : Array (String.Pos.Raw × Report) := #[]
        -- The initial goal, at `by`.
        if let some byStx := findByTactic? stx then
          if let some r := byStx[0].getRange? then
            out := out.push (r.stop, { ci := ci0, mctx := ti0.mctxBefore, goal? := some g0, ref := byStx[0] })
        -- The state after each step: (start, stop, report).
        let mut afters : Array (String.Pos.Raw × String.Pos.Raw × Report) := #[]
        for (ci, ti) in steps do
          if ti.stx.isOfKind ``Lean.Parser.Tactic.tacticSeq then
            -- The goal at the start of a tactic block (`| zero => ...`, `case h => ...`, nested
            -- `by`), reported on an empty range where the block starts.
            if let some p := ti.stx.getPos? (canonicalOnly := true) then
              out := out.push (p, { ci, mctx := ti.mctxBefore, goal? := ti.goalsBefore.head?,
                                     ref := Syntax.atom (.synthetic p p) "" })
            continue
          if ti.stx.isAtom || structuralKinds.contains ti.stx.getKind then continue
          let some r := ti.stx.getRange? (canonicalOnly := true) | continue
          afters := afters.push (r.start, r.stop,
            { ci, mctx := ti.mctxAfter, goal? := ti.goalsAfter.head?, ref := ti.stx })
        -- Steps that end at one position (a bullet `· tac` and its last tactic `tac`), from the
        -- innermost (latest start) to the outermost; of steps with the same range, only the
        -- outermost (the first, in pre-order: e.g. `rw` and the `rewrite` it expands to).
        let mut groups : Std.HashMap String.Pos.Raw (Array (String.Pos.Raw × Report)) := {}
        for (start, stop, rep) in afters do
          let g := groups.getD stop #[]
          unless g.any (·.1 == start) do groups := groups.insert stop (g.push (start, rep))
        for (stop, g) in groups do
          let g := g.qsort (fun a b => a.1 > b.1)
          let some (_, inner) := g[0]? | continue
          -- Like Lean's goal view (`InfoTree.goalsAt?`): at the end of the steps, and anywhere
          -- after them on the same line, the innermost state (at the end of a finished bullet:
          -- no goals). On a later line before the next token, at column `h`, the innermost step
          -- that starts at a column `≤ h`, or else the outermost: the state after the bullet
          -- shows where a tactic typed there would continue the outer proof.
          out := out.push (stop, inner)
          if g.size < 2 then continue
          let cols := g.map fun (start, _) => (text.toPosition start).column
          let pick (h : Nat) : Nat := (cols.findIdx? (· ≤ h)).getD (g.size - 1)
          let some (_, outer) := g.back? | continue
          let trailEnd : String.Pos.Raw := ⟨stop.byteIdx + outer.ref.getTrailingSize⟩
          let atEOF := trailEnd == text.source.rawEndPos
          let points := (cols.push 0).qsort (· < ·)
          let mut active := 0
          for l in [(text.toPosition stop).line + 1 : (text.toPosition trailEnd).line + 1] do
            for col in points do
              let p := text.ofPosition ⟨l, col⟩
              unless (p < trailEnd || atEOF && p == trailEnd) && text.toPosition p == ⟨l, col⟩ do break
              let i := pick col
              if i != active then
                if let some (_, rep) := g[i]? then
                  out := out.push (p, { rep with ref := Syntax.atom (.synthetic p p) "" })
                active := i
        -- One report per position (the last made), in document order.
        let mut byPos : Std.HashMap String.Pos.Raw Nat := {}
        for h : i in [:out.size] do
          byPos := byPos.insert out[i].1 i
        for (_, i) in byPos.toArray.qsort (fun a b => a.1 < b.1) do
          if let some (_, rep) := out[i]? then
            report rep.ci rep.mctx rep.goal? rep.ref
    -- Solved: no parse error, no error in this command and no `sorry` in the proof.
    unless stx.hasMissing || (← get).messages.hasErrors do
      if let some info := (← getEnv).find? name then
        if let some v := info.value? (allowOpaque := true) then
          unless v.hasSorry || info.type.hasSorry do
            logInfoAt declId m!"[solved]"

initialize addLinter hintLinter

end GameKit
