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
id: gym-book-4.find-the-ratio
title: "Equality in Cauchy–Schwarz"
difficulty: 3
tags: inequalities
needs: inequalities
goal_form: intro h1 h2 h3 h4
---

# Intro

The book asks for the value of the ratio; it is $\frac35$. We add $c + 2d \ne 0$ so that the ratio is defined.
-/

/-- Let $a, b, c, d \in \mathbb{R}$ with $a^2 + b^2 = 9$, $c^2 + d^2 = 25$, $ac + bd = 15$ and $c + 2d \ne 0$. Then $\dfrac{a + 2b}{c + 2d} = \dfrac35$. (Book, Exercise 9.E.5) -/
theorem book4_find_the_ratio (a b c d : ℝ) :
    a ^ 2 + b ^ 2 = 9 → c ^ 2 + d ^ 2 = 25 → a * c + b * d = 15 → c + 2 * d ≠ 0 → (a + 2 * b) / (c + 2 * d) = 3 / 5 := by
  hint (hidden := true) "Try `intro h1 h2 h3 h4`."
  intro h1 h2 h3 h4
  hint (hidden := true) "This is the equality case of Cauchy–Schwarz ($15 = 3 \\cdot 5$). Expand $(5a - 3c)^2 + (5b - 3d)^2$ using the three hypotheses."
  hint (hidden := true) "That sum is $25 \\cdot 9 - 30 \\cdot 15 + 9 \\cdot 25 = 0$, so $5a = 3c$ and $5b = 3d$. Then `div_eq_iff h4` and `linarith`."
  hint (hidden := true) "Try `have h : (5 * a - 3 * c) ^ 2 + (5 * b - 3 * d) ^ 2 = 0` and prove it with a `calc`."
  have h : (5 * a - 3 * c) ^ 2 + (5 * b - 3 * d) ^ 2 = 0 := by
    calc (5 * a - 3 * c) ^ 2 + (5 * b - 3 * d) ^ 2
        = 25 * (a ^ 2 + b ^ 2) - 30 * (a * c + b * d) + 9 * (c ^ 2 + d ^ 2) := by ring
      _ = 0 := by rw [h1, h2, h3]; norm_num
  have ha : 5 * a - 3 * c = 0 := by nlinarith [sq_nonneg (5 * a - 3 * c), sq_nonneg (5 * b - 3 * d)]
  have hb : 5 * b - 3 * d = 0 := by nlinarith [sq_nonneg (5 * a - 3 * c), sq_nonneg (5 * b - 3 * d)]
  rw [div_eq_iff h4]
  linarith

/-!
# On paper
Expanding,
$$(5a - 3c)^2 + (5b - 3d)^2 = 25(a^2 + b^2) - 30(ac + bd) + 9(c^2 + d^2) = 225 - 450 + 225 = 0.$$
A sum of two squares is zero only if both are, so $5a = 3c$ and $5b = 3d$. Hence $5(a + 2b) = 3(c + 2d)$, and since $c + 2d \ne 0$ we get $\dfrac{a + 2b}{c + 2d} = \dfrac35$.
-/
