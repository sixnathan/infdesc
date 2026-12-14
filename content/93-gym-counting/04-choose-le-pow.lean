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
id: gym-counting.choose-le-pow
title: One entry of a row
difficulty: 1
tags: binomial
---
-/

/-- For all $n, k$: $\binom{n}{k} \le 2^n$. -/
theorem gym_choose_le_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  hint (hidden := true) "Row $n$ of Pascal's triangle sums to $2^n$ (`Nat.sum_range_choose`), and one term of a sum of naturals is at most the sum (`Finset.single_le_sum`). Treat $k > n$ separately."
  hint (hidden := true) "For $k > n$, `Nat.choose_eq_zero_of_lt` makes the left side `0`."
  hint (hidden := true) "Try `by_cases hk : k < n + 1`."
  by_cases hk : k < n + 1
  · rw [← Nat.sum_range_choose]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    positivity

/-!
# On paper
$\binom{n}{k}$ counts the $k$-element subsets of an $n$-element set $A$, and these are among the
$2^n$ subsets of $A$. So $\binom{n}{k} \le 2^n$. (Algebraically: for $k \le n$ it is one of the
nonnegative terms of $\sum_{i=0}^{n} \binom{n}{i} = 2^n$; for $k > n$ it is $0$.)
-/
