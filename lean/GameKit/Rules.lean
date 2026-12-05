import Lean.Elab.Command
import Lean.Linter.Basic

/-!
Level rules for the game: which tactics and theorems a proof may use.

A level file states its rules before the exercise:

    #game_tactics intro exact apply
    #game_locked Nat.add_comm Nat.mul_comm

and a linter then reports every use of another tactic, or of a locked theorem, as an error in
each later declaration of the file.
-/

namespace GameKit
open Lean Elab Command

structure Rules where
  /-- Tactics a proof may use (by their leading keyword); `none` allows every tactic. -/
  tactics : Option (Array String) := none
  /-- Constants a proof may not mention by name. -/
  locked : NameSet := {}
  deriving Inhabited

initialize rulesRef : IO.Ref Rules ← IO.mkRef {}

syntax (name := gameTactics) "#game_tactics" (ppSpace colGt rawIdent)* : command
syntax (name := gameLocked) "#game_locked" (ppSpace colGt ident)* : command

@[command_elab gameTactics] def elabGameTactics : CommandElab := fun stx => do
  let names := stx[1].getArgs.map (·.getId.toString)
  rulesRef.modify ({ · with tactics := some names })

@[command_elab gameLocked] def elabGameLocked : CommandElab := fun stx => do
  let mut locked : NameSet := {}
  for id in stx[1].getArgs do
    for n in (← liftCoreM <| realizeGlobalConstWithInfos id) do
      locked := locked.insert n
  rulesRef.modify ({ · with locked })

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

partial def idents (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  match stx with
  | .ident .. => acc.push stx
  | .node _ _ args => args.foldl (fun acc a => idents a acc) acc
  | _ => acc

def rulesLinter : Linter where
  name := `GameKit.rules
  run stx := do
    let kind := stx.getKind
    if kind == ``gameTactics || kind == ``gameLocked then return
    let rules ← rulesRef.get
    if let some allowed := rules.tactics then
      for (t, k) in tactics stx do
        -- Separators and structural keywords are not tactics.
        unless allowed.contains k || k == ";" || k == "·" || k == "." || k == "<;>" || k == "(" do
          logErrorAt t m!"The tactic `{k}` is not available in this level."
    unless rules.locked.isEmpty do
      for id in idents stx do
        let names ← try liftCoreM (realizeGlobalConstWithInfos id) catch _ => pure []
        for n in names do
          if rules.locked.contains n then
            logErrorAt id m!"`{n}` is locked in this level."

initialize addLinter rulesLinter

end GameKit
