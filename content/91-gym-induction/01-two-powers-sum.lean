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
id: gym-induction.two-powers-sum
title: Powers of two add up
difficulty: 1
tags: induction sums
---
-/

/-- For every $n$, $\sum_{i=0}^{n-1} 2^i + 1 = 2^n$. -/
theorem gym_induction_two_powers_sum (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  hint (hidden := true) "Induct on $n$; split off the last term of the sum with `Finset.sum_range_succ`."
  hint (hidden := true) "Try `induction n with | zero => rfl | succ k ih => ...`."
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-!
# On paper
By induction on $n$. For $n = 0$ the sum is empty and $0 + 1 = 2^0$. Suppose $\sum_{i<k} 2^i + 1 = 2^k$. Then
$$\sum_{i<k+1} 2^i + 1 = \Big(\sum_{i<k} 2^i + 1\Big) + 2^k = 2^k + 2^k = 2^{k+1}.$$
-/
