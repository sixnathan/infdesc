import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: propositional.exfalso
title: From a contradiction, anything
new_tactics: exfalso
---

# Intro

One of the logical axioms in the book says that a contradiction implies *every* statement:
from `⊥` we may conclude anything. (This is sometimes called the *principle of explosion*.)

In Lean, `exfalso` changes any goal into `False`. That is useful when your hypotheses
contradict each other: prove `False` from them, and the original goal follows.
-/

/-- If $p$ and $\neg p$ are both true, then any $q$ is true. -/
theorem propositional_exfalso (p q : Prop) (hp : p) (hnp : ¬p) : q := by
  hint "There is no way to prove `q` directly. But your hypotheses contradict each other."
  hint (hidden := true) "Try `exfalso`."
  exfalso
  hint (hidden := true) "Try `exact hnp hp`."
  exact hnp hp

/-!
# Conclusion

`exfalso` throws away the goal, so only use it when you can really derive `False`.
-/
