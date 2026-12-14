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
---
-/

/-- Let $f : \mathbb{R} \to \mathbb{R}$ satisfy $f(x + y) = f(x) + f(y)$ for all $x, y$. Then there is $a \in \mathbb{R}$ with $f(x) = ax$ for all $x \in \mathbb{Q}$. (Book, Exercise 4.E.14(c)) -/
theorem gym_book2_additive_rationals (f : ℝ → ℝ) (hf : ∀ x y, f (x + y) = f x + f y) :
    ∃ a : ℝ, ∀ q : ℚ, f q = a * q := by
  hint (hidden := true) "Take $a = f(1)$. Show $f(kx) = k f(x)$ for $k \\in \\mathbb{Z}$; then for $q = m/d$, $d \\cdot f(q) = f(dq) = f(m) = am$."
  hint (hidden := true) "`Rat.cast_def q : (q : ℝ) = q.num / q.den`, and `q.den ≠ 0`."
  hint (hidden := true) "Try `have h0 : f 0 = 0`."
  have h0 : f 0 = 0 := by
    have h := hf 0 0
    rw [add_zero] at h
    linarith
  have hneg : ∀ x, f (-x) = -f x := by
    intro x
    have h := hf x (-x)
    rw [add_neg_cancel, h0] at h
    linarith
  have hnat : ∀ (k : ℕ) (x : ℝ), f (k * x) = k * f x := by
    intro k x
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul, hf, ih]
      ring
  have hZ : ∀ (k : ℤ) (x : ℝ), f (k * x) = k * f x := by
    intro k x
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · push_cast
      exact hnat m x
    · push_cast
      rw [neg_mul, hneg, hnat]
      ring
  refine ⟨f 1, fun q => ?_⟩
  have hd : (q.den : ℝ) ≠ 0 := by positivity
  have key : (q.den : ℝ) * (q : ℝ) = q.num := by
    rw [Rat.cast_def]
    field_simp
  have h1 := hnat q.den q
  rw [key] at h1
  have h2 := hZ q.num 1
  rw [mul_one] at h2
  apply mul_left_cancel₀ hd
  rw [← h1, h2, ← key]
  ring

/-!
# On paper
Let $a = f(1)$. As before $f(0) = 0$ and $f(-x) = -f(x)$. By induction on $k \in \mathbb{N}$, $f(kx) = f((k-1)x) + f(x) = kf(x)$, and with $f(-kx) = -kf(x)$ this holds for all $k \in \mathbb{Z}$. Now write $q = m/d$ with $m \in \mathbb{Z}$, $d \ge 1$. Then
$$d \, f(q) = f(dq) = f(m) = m f(1) = am,$$
so $f(q) = am/d = aq$.
-/
