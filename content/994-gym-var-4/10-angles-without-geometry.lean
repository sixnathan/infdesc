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
id: gym-var-4.angles-without-geometry
title: "Angles without geometry"
family: Squares are never negative
difficulty: 3
tags: inequalities squares bilinear abstract
needs: inequalities
---

# Intro

Think of `B u v` as a product of two vectors. It may be degenerate: `B v v = 0` is allowed for `v ≠ 0`. `c • u` is the vector `u` scaled by the real number `c` (type `\smul`).
-/

/-- Let $V$ be a real vector space and $B : V \times V \to \mathbb{R}$ a symmetric function that is linear in its first argument and satisfies $B(v, v) \ge 0$ for all $v$. Then $B(u, v)^2 \le B(u, u)\, B(v, v)$ for all $u, v \in V$. -/
theorem gym_var_4_angles_without_geometry {V : Type} [AddCommGroup V] [Module ℝ V] (B : V → V → ℝ)
    (symm : ∀ u v, B u v = B v u) (add : ∀ u v w, B (u + v) w = B u w + B v w)
    (smul : ∀ (c : ℝ) (u w : V), B (c • u) w = c * B u w) (pos : ∀ v, 0 ≤ B v v) (u v : V) :
    B u v ^ 2 ≤ B u u * B v v := by
  hint (hidden := true) "The only inequality you are given is $B(w, w) ≥ 0$. For which vectors $w$ could it say something about $u$ and $v$ together?"
  hint (hidden := true) "Use $w = su + tv$ for real $s, t$: $B(w, w) = s^2 B(u,u) + 2st B(u,v) + t^2 B(v,v)$. Then choose $s$ and $t$."
  hint (hidden := true) "$s = -B(u,v)$, $t = B(u,u)$ gives $B(u,u)·(B(u,u)B(v,v) - B(u,v)^2) ≥ 0$. If $B(u,u) = 0$, that says nothing: take $t = 1$ and a large $s$ to see that $B(u,v) = 0$."
  hint (hidden := true) "Try `have key : ∀ s t : ℝ, 0 ≤ s ^ 2 * B u u + 2 * s * t * B u v + t ^ 2 * B v v := by`."
  have key : ∀ s t : ℝ, 0 ≤ s ^ 2 * B u u + 2 * s * t * B u v + t ^ 2 * B v v := by
    intro s t
    have h := pos (s • u + t • v)
    rw [add, smul, smul, symm u, symm v, add, add, smul, smul, smul, smul, symm v u] at h
    linarith
  rcases (pos u).lt_or_eq with hu | hu
  · have h := key (-B u v) (B u u)
    have h2 : 0 ≤ B u u * (B u u * B v v - B u v ^ 2) := by linarith
    have h3 := nonneg_of_mul_nonneg_right h2 hu
    linarith
  · rw [← hu] at key ⊢
    by_cases h0 : B u v = 0
    · rw [h0]
      norm_num
    · exfalso
      have h := key (-(B v v + 1) / (2 * B u v)) 1
      have h2 : 2 * (-(B v v + 1) / (2 * B u v)) * 1 * B u v = -(B v v + 1) := by field_simp
      linarith

/-!
# Conclusion
The Cauchy–Schwarz inequality from its minimal hypotheses. With $B(x, y) = \sum x_i y_i$ it contains the plane and $n$ terms. Same choice of the best $t$ as for the parabola, and the same degenerate case $B(u,u) = 0$.

# On paper
Write $a = B(u,u)$, $b = B(u,v)$, $c = B(v,v)$. By symmetry $B$ is linear in its second argument too, so for all real $s, t$
$$0 \le B(su + tv, su + tv) = s^2 a + 2st\, b + t^2 c. \qquad (*)$$

*Case $a > 0$.* Put $s = -b$, $t = a$ in $(*)$: $0 \le ab^2 - 2ab^2 + a^2c = a(ac - b^2)$. Dividing by $a > 0$ gives $b^2 \le ac$.

*Case $a = 0$.* (As $a \ge 0$, this is the only other case.) Suppose $b \ne 0$. Put $t = 1$ and $s = -\frac{c+1}{2b}$ in $(*)$: $0 \le -(c+1) + c = -1$, a contradiction. So $b = 0$ and $b^2 = 0 = ac$.

Definiteness, that is, $B(v,v) = 0 \Rightarrow v = 0$, was never used.
-/
