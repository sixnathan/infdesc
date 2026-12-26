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
id: gym-var-4.a-parabola-above-the-axis
title: "A parabola above the axis"
family: Squares are never negative
difficulty: 3
tags: inequalities squares quadratics
needs: inequalities
goal_form: intro h
---
-/

/-- Let $A, B, C$ be real numbers with $At^2 + 2Bt + C \ge 0$ for every real $t$. Then $B^2 \le AC$. (Nothing is assumed about the sign of $A$, and $A = 0$ is allowed.) -/
theorem gym_var_4_a_parabola_above_the_axis (A B C : ℝ) :
    (∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C) → B ^ 2 ≤ A * C := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "You choose $t$. Where is the parabola lowest? Does it always have a lowest point?"
  hint (hidden := true) "If $A > 0$, use $t = -B/A$. If $A = 0$, the graph is a line. If $A < 0$, the parabola opens downwards. The last two must be dealt with separately."
  hint (hidden := true) "$A = 0$: if $B ≠ 0$, then $t = -(C + 1)/(2B)$ gives the value $-1$. $A < 0$: add the inequalities for $t$ and $-t$ with $t = 1 + C/(-A)$."
  hint (hidden := true) "Try `have hC := h 0`, then `rcases lt_trichotomy A 0 with hA | hA | hA`."
  have hC := h 0
  rcases lt_trichotomy A 0 with hA | hA | hA
  · exfalso
    have hC' : 0 ≤ C := by linarith
    have hq : 0 ≤ C / (-A) := div_nonneg hC' (by linarith)
    have hmul : C / (-A) * (-A) = C := div_mul_cancel₀ C (by linarith)
    have h1 := h (1 + C / (-A))
    have h2 := h (-(1 + C / (-A)))
    have h3 : 0 ≤ A * (1 + C / (-A)) ^ 2 + C := by linarith
    nlinarith
  · rw [hA] at h ⊢
    by_cases hB : B = 0
    · rw [hB]
      norm_num
    · exfalso
      have h1 := h (-(C + 1) / (2 * B))
      have h2 : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp
      linarith
  · have h1 := h (-B / A)
    have h2 : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
      field_simp
      ring
    have h3 := mul_nonneg hA.le h1
    linarith

/-!
# Conclusion
Now the non-negative quantity is given, for every $t$, and the skill is to evaluate it at the best $t$: completing the square, read backwards. The step that broke: dividing by $A$, so $A \le 0$ needs its own argument.

# On paper
Write $q(t) = At^2 + 2Bt + C$. In particular $C = q(0) \ge 0$.

*Case $A > 0$.* With $t = -B/A$: $0 \le q(-B/A) = \frac{B^2}{A} - \frac{2B^2}{A} + C = C - \frac{B^2}{A}$. Multiplying by $A > 0$ gives $B^2 \le AC$.

*Case $A = 0$.* If $B \neq 0$, then $t = -\frac{C+1}{2B}$ gives $q(t) = -(C+1) + C = -1 < 0$, a contradiction. So $B = 0$ and $B^2 = 0 = AC$.

*Case $A < 0$.* This cannot happen. Adding $q(t) \ge 0$ and $q(-t) \ge 0$ gives $At^2 + C \ge 0$ for all $t$. Take $t = 1 + \frac{C}{-A}$. Since $C \ge 0$, $t \ge 1$, so $t^2 \ge t$, and as $A < 0$,
$$At^2 + C \le At + C = A - C + C = A < 0,$$
a contradiction.
-/
