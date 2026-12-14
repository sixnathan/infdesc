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

A specific partial sum: $0 + 1 + 2 + 3 = 6$. One `rw` can use the same lemma several times:

```
rw [h, h, h]
```
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $0 + 1 + 2 + 3 = 6$. -/
theorem series_compute : partialSum (fun k => (k : ℝ)) 4 = 6 := by
  hint "How do the two previous levels turn four terms into numbers?"
  hint (hidden := true) "Peel off terms down to `Finset.range 0`, then compute."
  hint (hidden := true) "Try `unfold partialSum`, then `rw [Finset.sum_range_succ_comm, Finset.sum_range_succ_comm, Finset.sum_range_succ_comm, Finset.sum_range_succ_comm, Finset.range_zero, Finset.sum_empty]`."
  unfold partialSum
  rw [Finset.sum_range_succ_comm, Finset.sum_range_succ_comm, Finset.sum_range_succ_comm, Finset.sum_range_succ_comm,
    Finset.range_zero, Finset.sum_empty]
  hint (hidden := true) "Try `norm_num`."
  norm_num

/-!
# Conclusion

Lean wrote `4` as `3 + 1` by itself so that the lemma could match: numerals in `ℕ` unfold this way.

# On paper
Applying $s_{m+1} = a_m + s_m$ four times and then $s_0 = 0$, with $a_k = k$:
$$s_4 = 3 + s_3 = 3 + 2 + s_2 = 3 + 2 + 1 + s_1 = 3 + 2 + 1 + 0 + s_0 = 6 + 0 = 6.$$
-/
