import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Field.ZMod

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
  hint "There is nothing to split and no hypothesis that ends in `p`. What other strategy proves `p`?"
  hint (hidden := true) "Assume `p` is false and look for a contradiction."
  hint (hidden := true) "Try `by_contra hnp`."
  by_contra hnp
  hint "Which hypothesis can produce `False`?"
  hint (hidden := true) "`h` says that `¬p` leads to `False`, and you have `hnp : ¬p`."
  hint (hidden := true) "Try `exact h hnp`."
  exact h hnp

/-!
# Conclusion

Together with the previous level, you have shown that `p` and `¬¬p` always have the same
truth value.
-/
