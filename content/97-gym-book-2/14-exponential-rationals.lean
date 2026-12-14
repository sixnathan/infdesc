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
id: gym-book-2.exponential-rationals
title: Multiplicative functions on ℚ
difficulty: 3
tags: induction functional-equations
---

# Intro

Real powers are not in these imports. For $a > 0$, $a^{m/n}$ is the unique positive $y$ with $y^n = a^m$, so "$f(m/n) = a^{m/n}$" is stated that way.
-/

/-- Let $f : \mathbb{R} \to \mathbb{R}$ satisfy $f(0) > 0$ and $f(x + y) = f(x) f(y)$ for all $x, y$. Then there is $a > 0$ with $f(x) = a^x$ for all $x \in \mathbb{Q}$: for $m \in \mathbb{Z}$ and $n \ge 1$, $f(m/n) > 0$ and $f(m/n)^n = a^m$. (Book, Exercise 4.E.15) -/
theorem gym_book2_exponential_rationals (f : ℝ → ℝ) (h0 : 0 < f 0)
    (hf : ∀ x y, f (x + y) = f x * f y) :
    ∃ a : ℝ, 0 < a ∧ ∀ (m : ℤ) (n : ℕ), 0 < n → 0 < f (m / n) ∧ f (m / n) ^ n = a ^ m := by
  hint (hidden := true) "First $f(0) = 1$. Then $f(x) = f(x/2)^2 \\ge 0$ and $f(x) f(-x) = 1$, so $f > 0$. Take $a = f(1)$."
  hint (hidden := true) "Prove $f(kx) = f(x)^k$ for $k \\in \\mathbb{N}$ by induction, then for $k \\in \\mathbb{Z}$ (`zpow`). Finally $f(m/n)^n = f(n \\cdot m/n) = f(m \\cdot 1)$."
  hint (hidden := true) "Try `have h00 : f 0 = 1`."
  have h00 : f 0 = 1 := by
    have h := hf 0 0
    rw [add_zero] at h
    have h2 : f 0 * (f 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  have hinv : ∀ x, f x * f (-x) = 1 := by
    intro x
    rw [← hf, add_neg_cancel, h00]
  have hpos : ∀ x, 0 < f x := by
    intro x
    have h1 : f x = f (x / 2) * f (x / 2) := by rw [← hf, add_halves]
    have hne : f x ≠ 0 := by
      intro hx
      have := hinv x
      rw [hx, zero_mul] at this
      norm_num at this
    exact lt_of_le_of_ne (by rw [h1]; exact mul_self_nonneg _) (Ne.symm hne)
  have hnat : ∀ (k : ℕ) (x : ℝ), f (k * x) = f x ^ k := by
    intro k x
    induction k with
    | zero => simp [h00]
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul, hf, ih, pow_succ]
  have hZ : ∀ (k : ℤ) (x : ℝ), f (k * x) = f x ^ k := by
    intro k x
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · push_cast
      rw [hnat, zpow_natCast]
    · have h1 := hinv (m * x)
      push_cast
      rw [zpow_neg, zpow_natCast, ← hnat, neg_mul]
      have hp := hpos (m * x)
      field_simp
      linarith
  refine ⟨f 1, hpos 1, fun m n hn => ⟨hpos _, ?_⟩⟩
  have h1 := hnat n (m / n)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [show (n : ℝ) * (m / n) = m * 1 by field_simp, hZ] at h1
  exact h1.symm

/-!
# On paper
From $f(0) = f(0)^2$ and $f(0) > 0$ we get $f(0) = 1$, so $f(x)f(-x) = f(0) = 1$ and $f(x) \ne 0$. Also $f(x) = f(x/2)^2 \ge 0$, hence $f(x) > 0$ for all $x$. Let $a = f(1) > 0$.

By induction, $f(kx) = f((k-1)x) f(x) = f(x)^k$ for $k \in \mathbb{N}$; and $f(-kx) = 1/f(kx) = f(x)^{-k}$, so this holds for all $k \in \mathbb{Z}$. For $m \in \mathbb{Z}$ and $n \ge 1$,
$$f(m/n)^n = f(n \cdot m/n) = f(m \cdot 1) = a^m,$$
and $f(m/n) > 0$, so $f(m/n)$ is the positive $n$th root of $a^m$, which is $a^{m/n}$.
-/
