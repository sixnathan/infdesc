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
id: gym-book-4.squash-the-line
title: "Squashing the real line into (−1, 1)"
difficulty: 3
tags: bijective inequalities
needs: injections inequalities
---
-/

/-- The function $f(x) = \dfrac{x}{1 + |x|}$ is a bijection from $\mathbb{R}$ to the open interval $(-1, 1)$: it maps $\mathbb{R}$ into $(-1, 1)$, it is injective, and every $y \in (-1, 1)$ is a value. (Book, Exercise 10.1.5) -/
theorem book4_squash_the_line :
    (∀ x : ℝ, -1 < x / (1 + |x|) ∧ x / (1 + |x|) < 1) ∧
    (∀ x y : ℝ, x / (1 + |x|) = y / (1 + |y|) → x = y) ∧
    (∀ y : ℝ, -1 < y → y < 1 → ∃ x : ℝ, x / (1 + |x|) = y) := by
  hint (hidden := true) "Three parts. Into: $-|x| \\le x \\le |x| < 1 + |x|$. Injective: clear denominators, then split on the signs of $x$ and $y$. Onto: solve $\\frac{x}{1 + |x|} = y$, separately for $y \\ge 0$ and $y < 0$."
  hint (hidden := true) "`field_simp` clears the positive denominator $1 + |x|$ in equations and inequalities once `0 < 1 + |x|` is a hypothesis. For $y \\ge 0$ try $x = \\frac{y}{1 - y}$; for $y < 0$, $x = \\frac{y}{1 + y}$."
  hint (hidden := true) "Try `refine ⟨?_, ?_, ?_⟩`."
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hpos : 0 < 1 + |x| := by positivity
    have h1 := le_abs_self x
    have h2 := neg_abs_le x
    constructor
    · field_simp
      linarith
    · field_simp
      linarith
  · intro x y hxy
    have hx : 0 < 1 + |x| := by positivity
    have hy : 0 < 1 + |y| := by positivity
    field_simp at hxy
    by_cases h1 : 0 ≤ x <;> by_cases h2 : 0 ≤ y
    · rw [abs_of_nonneg h1, abs_of_nonneg h2] at hxy
      linarith
    · push Not at h2
      rw [abs_of_nonneg h1, abs_of_neg h2] at hxy
      nlinarith
    · push Not at h1
      rw [abs_of_neg h1, abs_of_nonneg h2] at hxy
      nlinarith
    · push Not at h1 h2
      rw [abs_of_neg h1, abs_of_neg h2] at hxy
      linarith
  · intro y h1 h2
    by_cases hy : 0 ≤ y
    · use y / (1 - y)
      have hpos : 0 < 1 - y := by linarith
      have hx : 0 ≤ y / (1 - y) := by positivity
      rw [abs_of_nonneg hx]
      field_simp
      ring
    · push Not at hy
      use y / (1 + y)
      have hpos : 0 < 1 + y := by linarith
      have hx : y / (1 + y) < 0 := by
        field_simp
        linarith
      rw [abs_of_neg hx]
      field_simp
      ring

/-!
# On paper
Into $(-1,1)$: since $-|x| \le x \le |x| < 1 + |x|$, dividing by $1 + |x| > 0$ gives $-1 < f(x) < 1$.

Injective: if $f(x) = f(y)$, then $x(1 + |y|) = y(1 + |x|)$. If $x, y \ge 0$ this reads $x + xy = y + xy$, so $x = y$; if $x, y < 0$ it reads $x - xy = y - xy$, again $x = y$. If $x \ge 0 > y$, it reads $x - xy = y + xy$, where the left side is $\ge 0$ and the right side is $< 0$, which is impossible; the case $x < 0 \le y$ is the same.

Onto: let $-1 < y < 1$. If $y \ge 0$, put $x = \frac{y}{1 - y} \ge 0$; then $1 + |x| = \frac{1}{1 - y}$ and $f(x) = y$. If $y < 0$, put $x = \frac{y}{1 + y} < 0$; then $1 + |x| = 1 - \frac{y}{1+y} = \frac{1}{1 + y}$ and again $f(x) = y$.
-/
