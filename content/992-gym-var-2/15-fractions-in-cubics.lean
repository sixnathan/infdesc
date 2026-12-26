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
id: gym-var-2.fractions-in-cubics
title: Fractional solutions of a cubic
difficulty: 3
family: Cancelling in a product
tags: divisibility number-theory polynomials rationals
needs: countable division
goal_form: intro h
---

# Intro

A rational $r$ in lowest terms: numerator `r.num` in ℤ, denominator `r.den` in ℕ, with `Rat.mul_den_eq_num`, `r.den_nz`, `r.reduced`.
-/

/-- Let $a, b, c \in \mathbb{Z}$ and let $r \in \mathbb{Q}$ satisfy $r^3 + ar^2 + br + c = 0$. Then $r$ is an integer, and it divides $c$. -/
theorem gym_var2_fractions_in_cubics (a b c : ℤ) (r : ℚ) :
    r ^ 3 + a * r ^ 2 + b * r + c = 0 → ∃ n : ℤ, r = n ∧ n ∣ c := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Write r in lowest terms and clear denominators. Which terms are divisible by the denominator? Useful: `Nat.Coprime.pow_right k : Nat.Coprime m n → Nat.Coprime m (n ^ k)`, `Int.natAbs_pow n k : (n ^ k).natAbs = n.natAbs ^ k` and `Int.natCast_dvd : (m : ℤ) ∣ n ↔ m ∣ n.natAbs`."
  hint (hidden := true) "With r = p/q: p³ + ap²q + bpq² + cq³ = 0, so q divides p³. But q is coprime to p."
  hint (hidden := true) "So q divides 1, q = 1 and r = p. For the second claim, look at which terms p divides."
  hint (hidden := true) "Start with `have hZ : r.num ^ 3 + a * r.num ^ 2 * r.den + b * r.num * r.den ^ 2 + c * r.den ^ 3 = 0`: prove it in ℚ from `Rat.mul_den_eq_num` and move it to ℤ with `exact_mod_cast`. `r.reduced` says numerator and denominator are coprime."
  have hr : r * r.den = r.num := Rat.mul_den_eq_num r
  have hQ : (r.num : ℚ) ^ 3 + a * r.num ^ 2 * r.den + b * r.num * r.den ^ 2 + c * r.den ^ 3 = 0 := by
    rw [← hr]
    calc (r * r.den) ^ 3 + a * (r * r.den) ^ 2 * r.den + b * (r * r.den) * r.den ^ 2 + c * r.den ^ 3
        = (r ^ 3 + a * r ^ 2 + b * r + c) * r.den ^ 3 := by ring
      _ = 0 := by rw [h, zero_mul]
  have hZ : r.num ^ 3 + a * r.num ^ 2 * r.den + b * r.num * r.den ^ 2 + c * r.den ^ 3 = 0 := by
    exact_mod_cast hQ
  have h1 : (r.den : ℤ) ∣ r.num ^ 3 :=
    ⟨-(a * r.num ^ 2 + b * r.num * r.den + c * r.den ^ 2), by linarith⟩
  have h2 : r.den ∣ r.num.natAbs ^ 3 := by
    rw [← Int.natAbs_pow, ← Int.natCast_dvd]
    exact h1
  have h3 : r.den = 1 := by
    have hc : Nat.Coprime r.den (r.num.natAbs ^ 3) := r.reduced.symm.pow_right 3
    exact Nat.dvd_one.mp (hc.dvd_of_dvd_mul_left (by rw [mul_one]; exact h2))
  rw [h3] at hZ hr
  refine ⟨r.num, ?_, -(r.num ^ 2 + a * r.num + b), ?_⟩
  · rw [← hr]
    norm_num
  · push_cast at hZ
    linarith

/-!
# Conclusion
From congruences to polynomials over $\mathbb{Q}$. The equation says that the denominator divides $p \cdot p \cdot p$, and all three factors can be cancelled because the fraction is in lowest terms.

# On paper
Write $r = p/q$ with $q > 0$ and $\gcd(p, q) = 1$. Multiplying the equation by $q^3$,
$$p^3 + ap^2q + bpq^2 + cq^3 = 0. \qquad (*)$$
So $q$ divides $p^3 = -q(ap^2 + bpq + cq^2)$. Since $q$ is coprime to $p$, it is coprime to $p^3$, and $q \mid p^3 \cdot 1$ gives $q \mid 1$. Hence $q = 1$ and $r = p$ is an integer.

With $q = 1$, $(*)$ reads $c = -p(p^2 + ap + b)$, so $p \mid c$.

For instance $\sqrt[3]{2}$ is irrational: it is a root of $x^3 - 2$, and none of $\pm 1, \pm 2$ is.
-/
