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
id: gym-book-1.no-unique-root
title: "Never a unique root"
difficulty: 3
tags: logic uniqueness reals
---

# Intro

You may need a real square root of $2$: `intermediate_value_Icc` applied to $t \mapsto t^2$ on $[0, 2]$ (continuous by `continuous_pow 2`) provides one.
-/

/-- For all $a \in \mathbb{R}$ with $a \ne -1$, there is not a unique $x \in \mathbb{R}$ with $x^4 - 2ax^2 + a^2 - 1 = 0$. (Book, Exercise 1.E.19) -/
theorem book1_no_unique_root (a : ℝ) (ha : a ≠ -1) : ¬ ∃! x : ℝ, x ^ 4 - 2 * a * x ^ 2 + a ^ 2 - 1 = 0 := by
  hint (hidden := true) "If $x$ is the unique root, so is $-x$, hence $x = 0$; then $a^2 = 1$, so $a = 1$. But for $a = 1$, $\\sqrt 2$ is a second root."
  hint (hidden := true) "Get $s$ with $s^2 = 2$ from `intermediate_value_Icc (show (0:ℝ) ≤ 2 by norm_num) (continuous_pow 2).continuousOn`, applied to `2 ∈ Set.Icc (0 ^ 2) (2 ^ 2)`."
  hint (hidden := true) "Try `rintro ⟨x, hx, huniq⟩`."
  rintro ⟨x, hx, huniq⟩
  have hneg : -x = x := by
    apply huniq (-x)
    show (-x) ^ 4 - 2 * a * (-x) ^ 2 + a ^ 2 - 1 = 0
    rw [show (-x) ^ 4 = x ^ 4 by ring, show (-x) ^ 2 = x ^ 2 by ring]
    exact hx
  have hx0 : x = 0 := by linarith
  rw [hx0] at hx huniq
  have ha1 : a = 1 := by
    have h2 : (a - 1) * (a + 1) = 0 := by
      rw [show (a - 1) * (a + 1) = 0 ^ 4 - 2 * a * 0 ^ 2 + a ^ 2 - 1 by ring]
      exact hx
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact absurd (by linarith) ha
  rw [ha1] at huniq
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2 by norm_num)
    (continuous_pow 2).continuousOn (show (2:ℝ) ∈ Set.Icc ((0:ℝ) ^ 2) (2 ^ 2) by norm_num)
  simp only at hs
  have hs4 : s ^ 4 = 4 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]
    norm_num
  have h0 := huniq s (by show s ^ 4 - 2 * 1 * s ^ 2 + 1 ^ 2 - 1 = 0; rw [hs4, hs]; norm_num)
  rw [h0] at hs
  norm_num at hs

/-!
# On paper
$\neg \exists! x, p(x)$ means: every root $x$ has another root $y \ne x$ (or there is no root). Suppose $x$ were the unique root. The polynomial only involves $x^4$ and $x^2$, so $-x$ is also a root and $-x = x$, giving $x = 0$. Then $a^2 - 1 = 0$, so $a = \pm 1$, and $a \ne -1$ leaves $a = 1$. Now the polynomial is $x^4 - 2x^2 = x^2(x^2 - 2)$, and $s = \sqrt 2$ (which exists by the intermediate value theorem) satisfies $s^4 - 2s^2 = 4 - 4 = 0$. Uniqueness gives $s = 0$, but $s^2 = 2 \ne 0$: a contradiction.
-/
