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
id: gym-var-2.only-three
title: The only possible ratio
difficulty: 3
family: Descent
tags: descent diophantine number-theory
needs: strong-induction division
---
-/

/-- Let $x, y, k \in \mathbb{N}$ with $x, y > 0$ and $x^2 + y^2 + 1 = kxy$. Then $k = 3$. -/
theorem gym_var2_only_three (k : ℕ) :
    ∀ x y : ℕ, 0 < x → 0 < y → x ^ 2 + y ^ 2 + 1 = k * x * y → k = 3 := by
  hint (hidden := true) "Find some solutions with k = 3: (1, 1), (2, 1), (5, 2), (13, 5), ... How is each one obtained from the previous one? Can you walk back from any solution?"
  hint (hidden := true) "Fix k and y. The equation is quadratic in x, so x has a partner t, the other root: x + t = ky and xt = y² + 1. Is t a positive natural number? How big is it?"
  hint (hidden := true) "If y < x then xt = y² + 1 < x², so t < x and (t, y) is a smaller solution with the same k. If x = y, then x² divides 1."
  hint (hidden := true) "Start with `have step : ∀ x y, 0 < y → y < x → x ^ 2 + y ^ 2 + 1 = k * x * y → ∃ t, 0 < t ∧ t < x ∧ t ^ 2 + y ^ 2 + 1 = k * t * y`, then do strong induction on x + y."
  have step : ∀ x y : ℕ, 0 < y → y < x → x ^ 2 + y ^ 2 + 1 = k * x * y →
      ∃ t, 0 < t ∧ t < x ∧ t ^ 2 + y ^ 2 + 1 = k * t * y := by
    intro x y hy hyx h
    have hdvd : x ∣ y ^ 2 + 1 := by
      have h1 : x ∣ x ^ 2 + (y ^ 2 + 1) := ⟨k * y, by rw [← add_assoc, h]; ring⟩
      exact (Nat.dvd_add_right (Dvd.intro_left x (by ring))).mp h1
    obtain ⟨t, ht⟩ := hdvd
    have hsum : x + t = k * y := by
      have hx : 0 < x := by omega
      apply Nat.eq_of_mul_eq_mul_left hx
      calc x * (x + t) = x ^ 2 + x * t := by ring
        _ = x ^ 2 + y ^ 2 + 1 := by rw [← ht]; ring
        _ = x * (k * y) := by rw [h]; ring
    refine ⟨t, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0] at ht
        omega
      · exact h0
    · by_contra hge
      push Not at hge
      nlinarith
    · calc t ^ 2 + y ^ 2 + 1 = t * (x + t) := by rw [add_assoc, ht]; ring
        _ = k * t * y := by rw [hsum]; ring
  have key : ∀ s x y : ℕ, x + y = s → 0 < x → 0 < y → x ^ 2 + y ^ 2 + 1 = k * x * y → k = 3 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro x y hs hx hy h
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · obtain ⟨t, ht0, htlt, ht⟩ := step y x hx hxy (by rw [add_comm (y ^ 2), h]; ring)
        exact ih (t + x) (by omega) t x rfl ht0 hx ht
      · obtain rfl := hxy
        have h1 : x ^ 2 ∣ 2 * x ^ 2 + 1 := ⟨k, by rw [two_mul, h]; ring⟩
        have h2 : x ^ 2 ∣ 1 := (Nat.dvd_add_right (Dvd.intro_left 2 rfl)).mp h1
        have h3 : x ^ 2 = 1 := Nat.dvd_one.mp h2
        have h4 : x = 1 := by nlinarith
        obtain rfl := h4
        omega
      · obtain ⟨t, ht0, htlt, ht⟩ := step x y hy hxy h
        exact ih (t + y) (by omega) t y rfl ht0 hy ht
  intro x y
  exact key (x + y) x y rfl

/-!
# Conclusion
Descent again, but dividing no longer produces the smaller solution. It comes from a second idea: an integer quadratic with one integer root has another, and the product of the roots says the other one is smaller.

# On paper
Fix $k$ and take a solution with $x + y$ least; by symmetry $x \ge y$.

*If $x = y$:* $2x^2 + 1 = kx^2$, so $x^2 \mid 1$, $x = 1$ and $k = 3$.

*If $x > y$:* since $x$ divides $kxy - x^2 = y^2 + 1$, write $y^2 + 1 = xt$ with $t \in \mathbb{N}$; clearly $t > 0$. Then $x^2 + xt = kxy$, so $x + t = ky$, and
$$t^2 + y^2 + 1 = t^2 + xt = t(x + t) = kty.$$
So $(t, y)$ is also a solution with the same $k$. Moreover $xt = y^2 + 1 < (y + 1)^2 \le x^2$ (as $y > 0$), so $t < x$ and $t + y < x + y$. This contradicts minimality. So $x = y$, and $k = 3$.
-/
