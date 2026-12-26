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
id: gym-book-4.telescoping-distance
title: "A path is at least as long as the jump"
difficulty: 2
tags: inequalities induction
needs: inequalities counting
---

# Intro

Indices are shifted by one from the book: the points are $a_0, \dots, a_n$ and the $k$th step is from $a_k$ to $a_{k+1}$.
-/

/-- For reals $a_0, a_1, \dots, a_n$: $|a_0 - a_n| \le \sum_{k<n} |a_k - a_{k+1}|$. (Book, Exercise 9.E.2) -/
theorem book4_telescoping_distance (a : ℕ → ℝ) (n : ℕ) :
    |a 0 - a n| ≤ ∑ k ∈ Finset.range n, |a k - a (k + 1)| := by
  hint (hidden := true) "Induct on $n$, adding one step at a time with the triangle inequality $|a_0 - a_{n+1}| \\le |a_0 - a_n| + |a_n - a_{n+1}|$."
  hint (hidden := true) "`abs_sub_le a b c : |a - c| ≤ |a - b| + |b - c|` and `Finset.sum_range_succ`."
  hint (hidden := true) "Try `induction n with` and close `zero` with `simp`."
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := abs_sub_le (a 0) (a n) (a (n + 1))
    linarith

/-!
# On paper
By induction on $n$. For $n = 0$ the left side is $|a_0 - a_0| = 0$ and the sum is empty. Assume the inequality for $n$. By the triangle inequality and the hypothesis,
$$|a_0 - a_{n+1}| \le |a_0 - a_n| + |a_n - a_{n+1}| \le \sum_{k<n} |a_k - a_{k+1}| + |a_n - a_{n+1}| = \sum_{k<n+1} |a_k - a_{k+1}|.$$
-/
