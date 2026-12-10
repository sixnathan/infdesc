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
id: series.compute
title: Computing a partial sum
---

# Intro

Time to compute a specific partial sum: $0 + 1 + 2 + 3 = 6$.

You can rewrite with the same lemma several times in one go: `rw [h, h, h]` rewrites with `h`
three times.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $0 + 1 + 2 + 3 = 6$. -/
theorem series_compute : partialSum (fun k => (k : ℝ)) 4 = 6 := by
  hint "How can you turn a sum of four terms into explicit numbers, using the two previous levels?"
  hint (hidden := true) "Peel off terms one at a time with `Finset.sum_range_succ_comm` until you
  reach `Finset.range 0`, remove that as in the first level, then do the arithmetic."
  hint (hidden := true) "`unfold partialSum`, then rewrite with `Finset.sum_range_succ_comm` four
  times and `Finset.range_zero, Finset.sum_empty` once."
  unfold partialSum
  rw [Finset.sum_range_succ_comm, Finset.sum_range_succ_comm, Finset.sum_range_succ_comm, Finset.sum_range_succ_comm,
    Finset.range_zero, Finset.sum_empty]
  hint (hidden := true) "`norm_num` finishes the arithmetic."
  norm_num

/-!
# Conclusion

Lean wrote `4` as `3 + 1` by itself so that `Finset.sum_range_succ_comm` could match: numerals of `ℕ`
unfold this way.
-/
