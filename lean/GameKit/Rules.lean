import Lean.Elab.Command
import Lean.Linter.Basic
import Lean.Server.InfoUtils

/-!
Level rules for the game: which tactics and theorems a proof may use.

A level document states its rules before the exercise:

    #game_mode relaxed                 -- optional; default `strict`
    #game_tactics intro exact apply
    #game_locked Nat.add_comm Nat.mul_comm

and a linter then reports every use of another tactic, or of a locked theorem, in each later
declaration of the file: as an error in strict mode, as a warning in relaxed mode.

The rules live in an environment extension (not an `IO.Ref`), so they are part of the command
snapshot that Lean's incremental elaboration reuses: editing the proof below them keeps them.
-/

namespace GameKit
open Lean Elab Command

inductive Mode where
  | strict
  | relaxed
  deriving Inhabited, BEq

structure Rules where
  /-- Tactics a proof may use (by their leading keyword); `none` allows every tactic. -/
  tactics : Option (Array String) := none
  /-- Constants a proof may not mention. -/
  locked : NameSet := {}
  mode : Mode := .strict
  deriving Inhabited

initialize rulesExt : EnvExtension Rules ← registerEnvExtension (pure {})

def getRules : CommandElabM Rules := return rulesExt.getState (← getEnv)

def modifyRules (f : Rules → Rules) : CommandElabM Unit :=
  modifyEnv (rulesExt.modifyState · f)

/-- Tactic keywords; those that are not identifiers (`contrapose!`) as string literals. -/
syntax (name := gameTactics) "#game_tactics" (ppSpace colGt (rawIdent <|> str))* : command
syntax (name := gameLocked) "#game_locked" (ppSpace colGt ident)* : command
syntax (name := gameMode) "#game_mode " (&"strict" <|> &"relaxed") : command

partial def tacticName? (stx : Syntax) : Option String :=
  match stx.isStrLit? with
  | some s => some s
  | none => if stx.isIdent then some stx.getId.toString else stx.getArgs.findSome? tacticName?

@[command_elab gameTactics] def elabGameTactics : CommandElab := fun stx => do
  let names := stx[1].getArgs.filterMap tacticName?
  modifyRules ({ · with tactics := some names })

@[command_elab gameLocked] def elabGameLocked : CommandElab := fun stx => do
  let mut locked : NameSet := {}
  for id in stx[1].getArgs do
    -- Names that do not exist here (a theorem from a module this level does not import, or one
    -- provided by a level that is not available yet) are ignored.
    let names ← try liftCoreM <| realizeGlobalConstWithInfos id catch _ => pure []
    for n in names do
      locked := locked.insert n
  modifyRules ({ · with locked })

@[command_elab gameMode] def elabGameMode : CommandElab := fun stx => do
  let relaxed := (stx[1].isAtom && stx[1].getAtomVal == "relaxed") || stx[1][0].getAtomVal == "relaxed"
  modifyRules ({ · with mode := if relaxed then .relaxed else .strict })

/-- The keyword a tactic starts with, e.g. `rw` for `rw [h]`. -/
partial def leadingAtom? : Syntax → Option String
  | .atom _ v => some v
  | .node _ _ args => args.findSome? leadingAtom?
  | _ => none

/-- Every tactic in `stx`, with the keyword it starts with. -/
partial def tactics (stx : Syntax) : Array (Syntax × String) :=
  go stx #[]
where
  go (stx : Syntax) (acc : Array (Syntax × String)) : Array (Syntax × String) :=
    match stx with
    | .node _ kind args =>
      let acc :=
        if kind == ``Lean.Parser.Tactic.tacticSeq1Indented || kind == ``Lean.Parser.Tactic.tacticSeqBracketed then
          args.foldl (fun acc a => a.getArgs.foldl (fun acc t =>
            match leadingAtom? t with
            | some k => if t.isAtom then acc else acc.push (t, k)
            | none => acc) acc) acc
        else acc
      args.foldl (fun acc a => go a acc) acc
    | _ => acc

/-- Tokens that may appear in a tactic sequence but are not tactics, and tactics that are always
allowed: `hint` does nothing in a player's proof, and `sorry` is a placeholder that never solves a
level. -/
def alwaysAllowed : List String := [";", "·", ".", "<;>", "(", "hint", "sorry"]

/-- Commands the rules do not apply to. -/
def exemptCommands : List Name :=
  [``gameTactics, ``gameLocked, ``gameMode, `GameKit.gameReference, `GameKit.gameProvided]

def rulesLinter : Linter where
  name := `GameKit.rules
  run stx := do
    if exemptCommands.contains stx.getKind then return
    let rules ← getRules
    let severity := if rules.mode == .relaxed then MessageSeverity.warning else .error
    if let some allowed := rules.tactics then
      for (t, k) in tactics stx do
        unless allowed.contains k || alwaysAllowed.contains k do
          logAt t m!"The tactic `{k}` is not available in this level." severity
    unless rules.locked.isEmpty do
      -- Every constant the elaborator resolved an identifier to (this sees through `open`,
      -- dot notation and simp/rw lemma lists, and ignores local hypotheses).
      let mut seen : Std.HashSet (String.Pos.Raw × Name) := {}
      for tree in ← getInfoTrees do
        let hits := tree.foldInfo (init := #[]) fun _ info acc =>
          match info with
          | .ofTermInfo ti =>
            match ti.expr.getAppFn.constName? with
            | some n =>
              if rules.locked.contains n && ti.stx.isIdent then acc.push (ti.stx, n) else acc
            | none => acc
          | _ => acc
        for (ref, n) in hits do
          let some pos := ref.getPos? (canonicalOnly := true) | continue
          if seen.contains (pos, n) then continue
          seen := seen.insert (pos, n)
          logAt ref m!"`{n}` is locked in this level." severity

initialize addLinter rulesLinter

end GameKit
