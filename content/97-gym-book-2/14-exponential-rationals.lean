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
needs: finite-sets inequalities
goal_form: intro h0 hf
---

# Intro

Real powers are not in these imports. For $a > 0$ and $m, n \in \mathbb{N}$ with $n \ge 1$, $a^{m/n}$ is the unique positive $y$ with $y^n = a^m$, and $a^{-m/n}$ the unique positive $y$ with $y^n a^m = 1$, so "$f(x) = a^x$" is stated that way.
-/

/-- Let $f : \mathbb{R} \to \mathbb{R}$ satisfy $f(0) > 0$ and $f(x + y) = f(x) f(y)$ for all $x, y$. Then there is $a > 0$ with $f(x) = a^x$ for all $x \in \mathbb{Q}$: for $m, n \in \mathbb{N}$ with $n \ge 1$, $f(x) > 0$ for every $x$, $f(m/n)^n = a^m$ and $f(-m/n)^n \, a^m = 1$. (Book, Exercise 4.E.15) -/
theorem gym_book2_exponential_rationals (f : ℝ → ℝ) :
    0 < f 0 → (∀ x y, f (x + y) = f x * f y) → ∃ a : ℝ, 0 < a ∧ (∀ x, 0 < f x) ∧
      ∀ m n : ℕ, 0 < n → f (m / n) ^ n = a ^ m ∧ f (-(m / n)) ^ n * a ^ m = 1 := by
  hint (hidden := true) "Try `intro h0 hf`."
  intro h0 hf
  hint (hidden := true) "First $f(0) = 1$. Then $f(x) = f(x/2)^2 \\ge 0$ and $f(x) f(-x) = 1$, so $f > 0$. Take $a = f(1)$."
  hint (hidden := true) "Prove $f(kx) = f(x)^k$ for $k \\in \\mathbb{N}$ by induction. Then $f(m/n)^n = f(n \\cdot m/n) = f(m \\cdot 1)$, and $f(-y) \\cdot f(y) = 1$."
  hint (hidden := true) "Try `have h00 : f 0 = 1`."
  have h00 : f 0 = 1 := by
    have h := hf 0 0
    rw [add_zero] at h
    nlinarith
  have hinv : ∀ x, f (-x) * f x = 1 := by
    intro x
    have e : -x + x = 0 := by ring
    rw [← hf, e, h00]
  have hpos : ∀ x, 0 < f x := by
    intro x
    have h1 := hf (x / 2) (x / 2)
    have e : x / 2 + x / 2 = x := by ring
    rw [e] at h1
    have hnn : 0 ≤ f x := by
      rw [h1]
      nlinarith [sq_nonneg (f (x / 2))]
    have hne : f x ≠ 0 := by
      intro hx
      have h2 := hinv x
      rw [hx, mul_zero] at h2
      norm_num at h2
    by_contra hc
    push Not at hc
    apply hne
    linarith
  have hnat : ∀ (k : ℕ) (x : ℝ), f (k * x) = f x ^ k := by
    intro k x
    induction k with
    | zero => simp [h00]
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul, hf, ih, pow_succ]
  use f 1
  refine ⟨hpos 1, hpos, ?_⟩
  intro m n hn
  have hn' : (n : ℝ) ≠ 0 := by
    norm_cast
    omega
  have hm : f m = f 1 ^ m := by
    have h := hnat m 1
    rw [mul_one] at h
    exact h
  constructor
  · have h1 := hnat n (m / n)
    have e : (n : ℝ) * (m / n) = m := by field_simp
    rw [e, hm] at h1
    rw [← h1]
  · have h1 := hnat n (-(m / n))
    have e : (n : ℝ) * (-(m / n)) = -m := by field_simp
    rw [e] at h1
    rw [← h1, ← hm]
    exact hinv m

/-!
# On paper
From $f(0) = f(0)^2$ and $f(0) > 0$ we get $f(0) = 1$, so $f(-x)f(x) = f(0) = 1$ and $f(x) \ne 0$. Also $f(x) = f(x/2)^2 \ge 0$, hence $f(x) > 0$ for all $x$. Let $a = f(1) > 0$.

By induction, $f(kx) = f((k-1)x) f(x) = f(x)^k$ for $k \in \mathbb{N}$, so $f(m) = a^m$. For $m, n \in \mathbb{N}$ with $n \ge 1$,
$$f(m/n)^n = f(n \cdot m/n) = f(m) = a^m, \qquad f(-m/n)^n a^m = f(-m) f(m) = f(0) = 1,$$
and $f > 0$, so $f(m/n) = a^{m/n}$ and $f(-m/n) = a^{-m/n}$.
-/
