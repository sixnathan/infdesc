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
id: gym-book-1.linear-injective-iff-surjective
title: "Linear maps of the plane"
difficulty: 3
tags: injective surjective linear-algebra
needs: injections inequalities
---
-/

/-- Let $a, b, c, d \in \mathbb{R}$ and $f : \mathbb{R}^2 \to \mathbb{R}^2$, $f(x, y) = (ax + by, cx + dy)$. Then $f$ is injective if and only if $f$ is surjective. (Book, Exercise 3.E.47: always true) -/
theorem book1_linear_injective_iff_surjective (a b c d : ℝ) :
    Function.Injective (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)) ↔
    Function.Surjective (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)) := by
  hint (hidden := true) "Show both are equivalent to $ad - bc \\ne 0$. If $ad - bc \\ne 0$, solve the equations (Cramer's rule). If $ad - bc = 0$, $(-b, a)$ or $(-d, c)$ or $(1, 0)$ is a nonzero vector sent to $0$, and $(1, 0)$, $(0, 1)$ are not both values."
  hint (hidden := true) "Prove four implications with `have`. For identities like $(ad - bc)(x - x') = d(\\dots) - b(\\dots)$ use `rw [show … by ring, h1, h2]`; for solving, `div_eq_iff hdet`."
  hint (hidden := true) "Try `have i1 : a * d - b * c ≠ 0 → Function.Injective (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)) := by`."
  -- if the determinant is nonzero, the map is injective
  have i1 : a * d - b * c ≠ 0 →
      Function.Injective (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)) := by
    rintro hdet ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hx : (a * d - b * c) * (x - x') = 0 := by
      rw [show (a * d - b * c) * (x - x') =
        d * (a * x + b * y - (a * x' + b * y')) - b * (c * x + d * y - (c * x' + d * y')) by ring,
        h1, h2]
      ring
    have hy : (a * d - b * c) * (y - y') = 0 := by
      rw [show (a * d - b * c) * (y - y') =
        a * (c * x + d * y - (c * x' + d * y')) - c * (a * x + b * y - (a * x' + b * y')) by ring,
        h1, h2]
      ring
    have hx' := (mul_eq_zero.mp hx).resolve_left hdet
    have hy' := (mul_eq_zero.mp hy).resolve_left hdet
    rw [Prod.mk.injEq]
    exact ⟨by linarith, by linarith⟩
  -- if the determinant is zero, some nonzero vector maps to 0
  have i2 : Function.Injective (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)) →
      a * d - b * c ≠ 0 := by
    intro hF hdet
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨ha, hb⟩ := hab
      by_cases hcd : c = 0 ∧ d = 0
      · obtain ⟨hc, hd⟩ := hcd
        have h := @hF (1, 0) (0, 0) (by simp [ha, hb, hc, hd])
        simp at h
      · have h := @hF (-d, c) (0, 0) (by simp [ha, hb]; ring)
        simp only [Prod.mk.injEq, neg_eq_zero] at h
        exact hcd ⟨h.2, h.1⟩
    · have h := @hF (-b, a) (0, 0) (by simp only [Prod.mk.injEq]; constructor <;> linarith)
      simp only [Prod.mk.injEq, neg_eq_zero] at h
      exact hab ⟨h.2, h.1⟩
  -- if the determinant is nonzero, solve the equations
  have s1 : a * d - b * c ≠ 0 →
      Function.Surjective (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)) := by
    rintro hdet ⟨u, v⟩
    refine ⟨((d * u - b * v) / (a * d - b * c), (a * v - c * u) / (a * d - b * c)), ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
      ring
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
      ring
  -- if the determinant is zero, (1, 0) and (0, 1) are not both hit
  have s2 : Function.Surjective (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)) →
      a * d - b * c ≠ 0 := by
    intro hF hdet
    obtain ⟨⟨x, y⟩, h⟩ := hF (1, 0)
    obtain ⟨⟨x', y'⟩, h'⟩ := hF (0, 1)
    simp only [Prod.mk.injEq] at h h'
    have hd : d = (a * d - b * c) * x := by
      rw [show (a * d - b * c) * x = d * (a * x + b * y) - b * (c * x + d * y) by ring, h.1, h.2]
      ring
    have hc : c = -(a * d - b * c) * y := by
      rw [show -(a * d - b * c) * y = c * (a * x + b * y) - a * (c * x + d * y) by ring, h.1, h.2]
      ring
    rw [hdet] at hd hc
    have h2 := h'.2
    rw [show c = 0 by linarith, show d = 0 by linarith] at h2
    linarith
  exact ⟨fun h ↦ s1 (i2 h), fun h ↦ i1 (s2 h)⟩

/-!
# On paper
Let $D = ad - bc$. If $D \ne 0$: from $f(x, y) = f(x', y')$, combining the two equations with $d, -b$ and $-c, a$ gives $D(x - x') = 0 = D(y - y')$, so $f$ is injective; and $f\big(\frac{du - bv}{D}, \frac{av - cu}{D}\big) = (u, v)$, so $f$ is surjective.

If $D = 0$: if $(a, b) \ne (0, 0)$, then $f(-b, a) = (0, D) = (0, 0) = f(0, 0)$; if $a = b = 0$ use $(-d, c)$ or, if that is $0$ too, $(1, 0)$. So $f$ is not injective. And if $f(x, y) = (1, 0)$, then $d = Dx = 0$ and $c = -Dy = 0$, so the second coordinate of $f$ is always $0$ and $(0, 1)$ is not a value. So $f$ is not surjective.

Thus both properties are equivalent to $D \ne 0$.
-/
