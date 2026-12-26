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
id: gym-book-1.unique-sum-of-squares
title: "A unique parameter"
difficulty: 2
tags: logic uniqueness reals
needs: numbers
---
-/

/-- There is a unique real number $a$ for which the equation $x^2 + a^2 = 0$ has a real solution $x$. (Book, Exercise 1.2.31(b)) -/
theorem book1_unique_sum_of_squares : ∃! a : ℝ, ∃ x : ℝ, x ^ 2 + a ^ 2 = 0 := by
  hint (hidden := true) "Existence: $a = 0$ with $x = 0$. Uniqueness: $x^2 + b^2 = 0$ and both squares are $≥ 0$, so $b^2 = 0$."
  hint (hidden := true) "`nlinarith [sq_nonneg x, sq_nonneg b]` gives $b^2 = 0$; then `pow_eq_zero_iff two_ne_zero`."
  hint (hidden := true) "Try `refine ⟨0, ⟨0, by norm_num⟩, ?_⟩`."
  refine ⟨0, ⟨0, by norm_num⟩, ?_⟩
  rintro b ⟨x, hx⟩
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg b]
  exact (pow_eq_zero_iff two_ne_zero).mp hb

/-!
# On paper
Existence: for $a = 0$, $x = 0$ solves $x^2 + 0^2 = 0$.

Uniqueness: suppose $b \in \mathbb{R}$ and $x^2 + b^2 = 0$ for some real $x$. Since $x^2 \ge 0$ and $b^2 \ge 0$ and they sum to $0$, both are $0$; in particular $b^2 = 0$, so $b = 0$. Hence $0$ is the only such number.
-/
