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
id: series.one-more-term
title: One more term
new_theorems: Finset.sum_range_succ_comm
---

# Intro

Going from `n` terms to `n + 1` terms adds exactly the term `a n`:

$$s_{n+1} = a_n + s_n.$$

* `Finset.sum_range_succ_comm f n : ∑ k ∈ Finset.range (n + 1), f k = f n + ∑ k ∈ Finset.range n, f k`

Together with the empty sum, this is the recursive description of partial sums.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $s_{n+1} = a_n + s_n$. -/
theorem series_one_more_term (a : ℕ → ℝ) (n : ℕ) : partialSum a (n + 1) = a n + partialSum a n := by
  hint "First make the sums visible."
  hint (hidden := true) "`unfold partialSum`"
  unfold partialSum
  hint "The left-hand side has one more term than the sum on the right. Peel it off."
  hint (hidden := true) "`rw [Finset.sum_range_succ_comm]`"
  rw [Finset.sum_range_succ_comm]

/-!
# Conclusion

This is the rewrite you will use most in this world.
-/
