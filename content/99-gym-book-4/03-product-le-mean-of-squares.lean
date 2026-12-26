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
id: gym-book-4.product-le-mean-of-squares
title: "The product is at most the mean of the squares"
difficulty: 1
tags: inequalities
needs: numbers
---

# Intro

The book assumes $a, b > 0$; the inequality holds for all reals, so no hypotheses are needed.
-/

/-- For all reals $a, b$: $\dfrac{a^2 + b^2}{2} \ge ab$. (Book, Exercise 9.1.24) -/
theorem book4_product_le_mean_of_squares (a b : ℝ) : (a ^ 2 + b ^ 2) / 2 ≥ a * b := by
  hint (hidden := true) "Clear the denominator; the difference is a square."
  hint (hidden := true) "`le_div_iff₀` moves the $2$ across; then `nlinarith` with `sq_nonneg (a - b)`."
  hint (hidden := true) "Try `rw [ge_iff_le, le_div_iff₀ (by norm_num)]`."
  rw [ge_iff_le, le_div_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (a - b)]

/-!
# On paper
Since squares are non-negative, $0 \le (a - b)^2 = a^2 - 2ab + b^2$. Hence $2ab \le a^2 + b^2$, and dividing by $2$ gives $ab \le \dfrac{a^2 + b^2}{2}$. Equality holds exactly when $a = b$.
-/
