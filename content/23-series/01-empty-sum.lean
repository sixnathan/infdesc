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
id: series.empty-sum
title: The empty sum
new_theorems: Finset.range_zero Finset.sum_empty
new_definitions: partialSum
---

# Intro

The partial sum `partialSum a n` adds the first `n` terms `a 0, a 1, …, a (n - 1)`. With
`n = 0` there are no terms at all, and an empty sum is `0`.

`partialSum` is a definition: `unfold partialSum` replaces it by the `∑` it stands for.
Two new lemmas:

* `Finset.range_zero : Finset.range 0 = ∅` — there are no natural numbers below `0`;
* `Finset.sum_empty : ∑ x ∈ ∅, f x = 0` — a sum over the empty set is `0`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- The partial sum of no terms is $0$. -/
theorem series_empty_sum (a : ℕ → ℝ) : partialSum a 0 = 0 := by
  hint "`partialSum` hides the sum. Make it visible."
  hint (hidden := true) "`unfold partialSum`"
  unfold partialSum
  hint "What is `Finset.range 0`, and what is a sum over it?"
  hint (hidden := true) "Rewrite with the two new lemmas, one after the other."
  hint (hidden := true) "`rw [Finset.range_zero, Finset.sum_empty]`"
  rw [Finset.range_zero, Finset.sum_empty]

/-!
# Conclusion

`rw` closed the goal by itself: after rewriting, the goal was `0 = 0`, and `rw` always tries
`rfl` at the end.
-/
