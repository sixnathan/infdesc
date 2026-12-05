import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: propositional.by-contra
title: Proof by contradiction
new_tactics: by_contra
---

# Intro

**Strategy (proof by contradiction).** To prove `p`, assume `¬p` and derive a contradiction.

This is different from proving a negation: there we assumed `p` to prove `¬p`. Here we assume
`¬p` to prove `p`. The step from "`¬p` is impossible" to "`p` is true" relies on the
*law of excluded middle*: every proposition is true or false.

In Lean, `by_contra hnp` adds the hypothesis `hnp : ¬p` (where `p` is the goal) and changes the
goal to `False`.
-/

/-- Double negation elimination: if $\neg\neg p$ then $p$. -/
theorem propositional_by_contra (p : Prop) (h : ¬¬p) : p := by
  hint "Assume `p` is false and look for a contradiction."
  hint (hidden := true) "Try `by_contra hnp`."
  by_contra hnp
  hint "`h` says that `¬p` leads to `False`, and you have `hnp : ¬p`."
  hint (hidden := true) "Try `exact h hnp`."
  exact h hnp

/-!
# Conclusion

Together with the previous level, you have shown that `p` and `¬¬p` always have the same
truth value.
-/
