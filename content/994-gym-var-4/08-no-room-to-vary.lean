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
id: gym-var-4.no-room-to-vary
title: "No room to vary"
family: Squares are never negative
difficulty: 2
tags: inequalities squares
needs: counting
goal_form: intro h1 h2
---
-/

/-- Let $x_0, \dots, x_{n-1}$ be real numbers with $\sum_{i<n} x_i = n$ and $\sum_{i<n} x_i^2 \le n$. Then all of them are equal to $1$. -/
theorem gym_var_4_no_room_to_vary (n : ℕ) (x : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, x i = n) → (∑ i ∈ Finset.range n, x i ^ 2 ≤ n) → ∀ i < n, x i = 1 := by
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint (hidden := true) "How can you measure, with a single number, how far all the $x_i$ together are from $1$?"
  hint (hidden := true) "Compute $∑ (x_i - 1)^2$ from the two given sums."
  hint (hidden := true) "$∑ (x_i - 1)^2 = ∑ x_i^2 - 2 ∑ x_i + n ≤ 0$. A sum of non-negative terms that is $≤ 0$ has only zero terms: `Finset.single_le_sum`."
  hint (hidden := true) "Try `have key : ∑ i ∈ Finset.range n, (x i - 1) ^ 2 = ∑ i ∈ Finset.range n, x i ^ 2 - 2 * ∑ i ∈ Finset.range n, x i + n := by`."
  have key : ∑ i ∈ Finset.range n, (x i - 1) ^ 2
      = ∑ i ∈ Finset.range n, x i ^ 2 - 2 * ∑ i ∈ Finset.range n, x i + n := by
    have h : ∀ i ∈ Finset.range n, (x i - 1) ^ 2 = x i ^ 2 - 2 * x i + 1 := fun i _ => by ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    simp
  intro i hi
  have hle : (x i - 1) ^ 2 ≤ ∑ i ∈ Finset.range n, (x i - 1) ^ 2 :=
    Finset.single_le_sum (f := fun i => (x i - 1) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_range.mpr hi)
  have hz : (x i - 1) ^ 2 = 0 := by linarith [sq_nonneg (x i - 1)]
  have := pow_eq_zero_iff two_ne_zero |>.mp hz
  linarith

/-!
# Conclusion
The same step as before (a sum of squares that is $\le 0$ has only zero terms), but nobody showed you the squares: you had to find the quantity $\sum (x_i - 1)^2$, and there are $n$ of them now.

# On paper
Consider the total squared distance from $1$:
$$\sum_{i<n} (x_i - 1)^2 = \sum_{i<n} x_i^2 - 2\sum_{i<n} x_i + \sum_{i<n} 1 \le n - 2n + n = 0,$$
where we used $\sum x_i^2 \le n$, $\sum x_i = n$, and that the last sum has $n$ terms.

Let $i < n$. All terms $(x_j - 1)^2$ are non-negative, so the single term $(x_i - 1)^2$ is at most the whole sum:
$$0 \le (x_i - 1)^2 \le \sum_{j<n} (x_j-1)^2 \le 0.$$
Hence $(x_i - 1)^2 = 0$, so $x_i - 1 = 0$ and $x_i = 1$. As $i$ was arbitrary, all the numbers equal $1$. (For $n = 0$ there is nothing to prove.)
-/
