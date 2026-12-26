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
id: gym-book-2.additive-rationals
title: Additive functions on ℚ
difficulty: 3
tags: induction functional-equations
needs: finite-sets inequalities
goal_form: intro hf
---
-/

/-- Let $f : \mathbb{R} \to \mathbb{R}$ satisfy $f(x + y) = f(x) + f(y)$ for all $x, y$. Then there is $a \in \mathbb{R}$ with $f(x) = ax$ for all $x \in \mathbb{Q}$, that is, $f(m/d) = a \cdot m/d$ and $f(-m/d) = a \cdot (-m/d)$ for all $m, d \in \mathbb{N}$ with $d > 0$. (Book, Exercise 4.E.14(c)) -/
theorem gym_book2_additive_rationals (f : ℝ → ℝ) :
    (∀ x y, f (x + y) = f x + f y) → ∃ a : ℝ, ∀ m d : ℕ, 0 < d → f (m / d) = a * (m / d) ∧ f (-(m / d)) = a * (-(m / d)) := by
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint (hidden := true) "Take $a = f(1)$. Show $f(0) = 0$, $f(-x) = -f(x)$ and $f(kx) = k f(x)$ for $k \\in \\mathbb{N}$; then $d \\cdot f(m/d) = f(d \\cdot m/d) = f(m \\cdot 1) = am$."
  hint (hidden := true) "Try `have h0 : f 0 = 0`, `have hneg : ∀ x, f (-x) = -f x` and `have hnat : ∀ (k : ℕ) (x : ℝ), f (k * x) = k * f x`."
  hint (hidden := true) "For the main step, `have h1 := hnat d (m / d)` and rewrite `(d : ℝ) * (m / d)` as `m * 1` (by `field_simp`, once you know `(d : ℝ) ≠ 0`)."
  have h0 : f 0 = 0 := by
    have h := hf 0 0
    rw [add_zero] at h
    linarith
  have hneg : ∀ x, f (-x) = -f x := by
    intro x
    have h := hf x (-x)
    have e : x + -x = 0 := by ring
    rw [e, h0] at h
    linarith
  have hnat : ∀ (k : ℕ) (x : ℝ), f (k * x) = k * f x := by
    intro k x
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul, hf, ih]
      ring
  use f 1
  intro m d hd
  have hd' : (d : ℝ) ≠ 0 := by
    norm_cast
    omega
  have key : f (m / d) = f 1 * (m / d) := by
    have h1 := hnat d (m / d)
    have e : (d : ℝ) * (m / d) = m * 1 := by field_simp
    rw [e, hnat m 1] at h1
    field_simp
    linarith
  constructor
  · exact key
  · rw [hneg, key]
    ring

/-!
# On paper
Let $a = f(1)$. As before $f(0) = 0$ and $f(-x) = -f(x)$. By induction on $k \in \mathbb{N}$, $f(kx) = f((k-1)x) + f(x) = kf(x)$. Every rational is $m/d$ or $-m/d$ with $m, d \in \mathbb{N}$ and $d \ge 1$. Then
$$d \, f(m/d) = f(d \cdot m/d) = f(m) = m f(1) = am,$$
so $f(m/d) = am/d$, and $f(-m/d) = -f(m/d) = a \cdot (-m/d)$.
-/
