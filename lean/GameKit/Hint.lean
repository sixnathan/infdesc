import Lean.Elab.Tactic.Basic

/-!
`hint` steps inside a level's sample solution mark the goal states where a player should see a
hint. In the sample solution they do nothing; GameKit's hint matcher (to do) records the goal at
each `hint` and shows its text to a player whose goal matches.

    hint "Use `constructor` to split the goal."
    hint (hidden := true) "Try `exact hp`."
-/

namespace GameKit
open Lean Elab Tactic

syntax (name := hintTac) "hint" (" (" &"hidden" " := " (&"true" <|> &"false") ")")? (ppSpace str)+ : tactic

@[tactic hintTac] def evalHint : Tactic := fun _ => pure ()

end GameKit
