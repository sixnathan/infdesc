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
id: gym-book-4.abs-of-sum
title: "The triangle inequality for sums"
difficulty: 2
tags: inequalities induction
needs: inequalities counting
---
-/

/-- For all $n$ and reals $x_0, \dots, x_{n-1}$: $\left|\sum_{i<n} x_i\right| \le \sum_{i<n} |x_i|$. (Book, Exercise 9.1.11) -/
theorem book4_abs_of_sum (n : ℕ) (x : ℕ → ℝ) :
    |∑ i ∈ Finset.range n, x i| ≤ ∑ i ∈ Finset.range n, |x i| := by
  hint (hidden := true) "Induct on $n$. The step is the two-term triangle inequality applied to the old sum and the new term."
  hint (hidden := true) "`Finset.sum_range_succ` peels off the last term; `abs_add_le a b : |a + b| ≤ |a| + |b|`."
  hint (hidden := true) "Try `induction n with` and handle `zero` with `simp`."
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := abs_add_le (∑ i ∈ Finset.range n, x i) (x n)
    linarith

/-!
# On paper
By induction on $n$. For $n = 0$ both sides are $0$. Suppose the inequality holds for $n$, and write $S = \sum_{i<n} x_i$. By the triangle inequality and the induction hypothesis,
$$\Big|\sum_{i<n+1} x_i\Big| = |S + x_n| \le |S| + |x_n| \le \sum_{i<n}|x_i| + |x_n| = \sum_{i<n+1}|x_i|.$$
-/
