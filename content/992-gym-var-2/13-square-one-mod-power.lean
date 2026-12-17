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
id: gym-var-2.square-one-mod-power
title: Square roots of one
difficulty: 2
family: Cancelling in a product
tags: number-theory primes
---
-/

/-- Let $p$ be an odd prime, $k \in \mathbb{N}$ and $x \in \mathbb{Z}$. If $p^k \mid x^2 - 1$, then $p^k \mid x - 1$ or $p^k \mid x + 1$. -/
theorem gym_var2_square_one_mod_power (p k : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (x : ℤ)
    (h : (p : ℤ) ^ k ∣ x ^ 2 - 1) : (p : ℤ) ^ k ∣ x - 1 ∨ (p : ℤ) ^ k ∣ x + 1 := by
  hint (hidden := true) "Factor x² - 1. A product of two numbers can be divisible by 9 with each factor only divisible by 3. Can that happen here?"
  hint (hidden := true) "If p divided both x - 1 and x + 1, it would divide their difference."
  hint (hidden := true) "So p doesn't divide one of the factors. That factor is coprime to p, hence to p^k, and can be cancelled."
  hint (hidden := true) "Try `have cop : ∀ y : ℤ, ¬ (p : ℤ) ∣ y → Int.gcd ((p : ℤ) ^ k) y = 1`, with `Int.gcd_def`, `Int.natAbs_pow`, `Nat.Coprime.pow_left`. Euclid's lemma in ℤ: `Int.dvd_of_dvd_mul_left_of_gcd_one`, `Int.dvd_of_dvd_mul_right_of_gcd_one`."
  have cop : ∀ y : ℤ, ¬ (p : ℤ) ∣ y → Int.gcd ((p : ℤ) ^ k) y = 1 := by
    intro y hy
    rw [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast]
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd, ← Int.natCast_dvd]
    exact hy
  have hfac : (p : ℤ) ^ k ∣ (x - 1) * (x + 1) := by
    rw [show (x - 1) * (x + 1) = x ^ 2 - 1 by ring]
    exact h
  by_cases h1 : (p : ℤ) ∣ x - 1
  · have h3 : ¬ (p : ℤ) ∣ x + 1 := by
      intro h3
      have h4 : (p : ℤ) ∣ 2 := by
        have := dvd_sub h3 h1
        rw [show x + 1 - (x - 1) = 2 by ring] at this
        exact this
      have h5 := Int.le_of_dvd (by norm_num) h4
      have := hp.two_le
      omega
    left
    exact Int.dvd_of_dvd_mul_left_of_gcd_one hfac (cop _ h3)
  · right
    exact Int.dvd_of_dvd_mul_right_of_gcd_one hfac (cop _ h1)

/-!
# Conclusion
A prime dividing a product divides a factor; a prime *power* need not. It works here because $p$ can't share itself between the two factors. What cancels is a factor coprime to the modulus.

# On paper
We have $p^k \mid (x - 1)(x + 1)$. The prime $p$ can't divide both factors: otherwise it divides $(x + 1) - (x - 1) = 2$, so $p = 2$, which is excluded.

If $p \nmid x + 1$, then $p$, being prime, is coprime to $x + 1$, and hence so is $p^k$: a common prime divisor of $p^k$ and $x + 1$ could only be $p$. A number that divides a product and is coprime to one factor divides the other, so $p^k \mid x - 1$.

If $p \nmid x - 1$, then in the same way $p^k \mid x + 1$.

At least one of the two cases occurs.
-/
