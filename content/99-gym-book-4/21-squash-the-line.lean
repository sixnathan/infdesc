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
tags: cardinality bijections
---

# Intro

`Set.BijOn f A B`: $f$ maps $A$ into $B$, is injective on $A$, and hits every point of $B$. We prove the bijection; the cardinality consequence is not asked.
-/

/-- The function $f(x) = \dfrac{x}{1 + |x|}$ is a bijection from $\mathbb{R}$ to the open interval $(-1, 1)$. (Book, Exercise 10.1.5) -/
theorem book4_squash_the_line : Set.BijOn (fun x : ℝ => x / (1 + |x|)) Set.univ (Set.Ioo (-1) 1) := by
  hint (hidden := true) "Three parts. Maps into: $|x| < 1 + |x|$. Injective: cross-multiply and split on the signs of $x$ and $y$. Surjective: the inverse is $y \\mapsto \\frac{y}{1 - |y|}$."
  hint (hidden := true) "`lt_div_iff₀` and `div_lt_iff₀` clear denominators; `div_eq_div_iff` for injectivity, then `le_total 0 x` with `abs_of_nonneg`/`abs_of_nonpos`; for the inverse, `abs_div` and `field_simp`."
  hint (hidden := true) "Try `refine ⟨?_, ?_, ?_⟩`."
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    have hpos : 0 < 1 + |x| := by positivity
    rw [Set.mem_Ioo, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
    constructor <;> linarith [le_abs_self x, neg_abs_le x]
  · intro x _ y _ hxy
    have hx : 0 < 1 + |x| := by positivity
    have hy : 0 < 1 + |y| := by positivity
    dsimp only at hxy
    rw [div_eq_div_iff hx.ne' hy.ne'] at hxy
    rcases le_total 0 x with h1 | h1 <;> rcases le_total 0 y with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2] at hxy; nlinarith
    · rw [abs_of_nonneg h1, abs_of_nonpos h2] at hxy; nlinarith
    · rw [abs_of_nonpos h1, abs_of_nonneg h2] at hxy; nlinarith
    · rw [abs_of_nonpos h1, abs_of_nonpos h2] at hxy; nlinarith
  · intro y hy
    rw [Set.mem_Ioo] at hy
    have hlt : |y| < 1 := abs_lt.mpr hy
    have hpos : 0 < 1 - |y| := by linarith
    refine ⟨y / (1 - |y|), Set.mem_univ _, ?_⟩
    dsimp only
    rw [abs_div, abs_of_pos hpos]
    field_simp
    ring

/-!
# On paper
Maps into $(-1,1)$: since $-|x| \le x \le |x| < 1 + |x|$, dividing by $1 + |x| > 0$ gives $-1 < f(x) < 1$.

Injective: if $f(x) = f(y)$, then $x(1 + |y|) = y(1 + |x|)$, so $x$ and $y$ have the same sign (or one is $0$, forcing the other to be $0$). If both are $\ge 0$ this reads $x + xy = y + xy$, so $x = y$; if both are $\le 0$ it reads $x - xy = y - xy$, again $x = y$.

Surjective: given $|y| < 1$, let $x = \frac{y}{1 - |y|}$. Then $|x| = \frac{|y|}{1 - |y|}$, so $1 + |x| = \frac{1}{1 - |y|}$ and $f(x) = y$.
-/
