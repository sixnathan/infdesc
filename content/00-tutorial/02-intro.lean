import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: tutorial.intro
title: Assume, then show
new_tactics: intro
---

# Intro

The arrow `P → Q` reads "if `P` then `Q`". To prove such a statement, you assume `P` and then
show `Q`.

The tactic `intro h` does the assuming: it moves `P` above the line as a new hypothesis called
`h`, and leaves `Q` as the goal. You choose the name.
-/


/-- If `Q` holds, then `P` implies `Q`, whatever `P` is. -/
theorem tutorial_intro (P Q : Prop) (hq : Q) : P → Q := by
  hint "The goal is an implication. Start with `intro hp` to assume `P`."
  intro hp
  hint "You now have `{hp} : P` above the line, but the goal `Q` does not need it."
  hint (hidden := true) "The hypothesis `hq` proves `Q`: finish with `exact hq`."
  exact hq

/-!
# Conclusion

`intro` is how every "suppose that..." in a written proof starts. Notice that the assumption
went unused: a hypothesis you may use is not one you must use.
-/
