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
id: gym-var-2.just-out-of-reach
title: Just out of reach
difficulty: 2
family: Combining two numbers
tags: frobenius gcd number-theory
blocked_theorems: Nat.Coprime.mul_add_mul_ne_mul
needs: division
goal_form: intro ha hb hab
---
-/

/-- Let $a, b \in \mathbb{N}$ be positive and coprime, so that every integer is $ax + by$ for some integers $x, y$. The number $ab - a - b$ is *not* of this form with $x, y \in \mathbb{N}$: there are no $x, y \in \mathbb{N}$ with $ax + by + a + b = ab$. (Inspired by MIT 18.781.) -/
theorem gym_var2_just_out_of_reach (a b : ℕ) :
    0 < a → 0 < b → Nat.Coprime a b → (¬ ∃ x y : ℕ, a * x + b * y + a + b = a * b) := by
  hint (hidden := true) "Try `intro ha hb hab`."
  intro ha hb hab
  hint (hidden := true) "Try a = 5, b = 7, so ab - a - b = 23. Why can't 5x + 7y be 23? Group the terms of the equation by their factors a and b."
  hint (hidden := true) "a(x + 1) + b(y + 1) = ab. What does a divide? What does b divide?"
  hint (hidden := true) "Since a and b are coprime, a ∣ y + 1 and b ∣ x + 1. These are positive, so x + 1 ≥ b and y + 1 ≥ a. Compare sizes."
  hint (hidden := true) "Try `rintro ⟨x, y, h⟩`, then `have h' : a * (x + 1) + b * (y + 1) = a * b`. Useful: `Nat.Coprime.dvd_of_dvd_mul_left`, `Nat.dvd_add_right`."
  rintro ⟨x, y, h⟩
  have h' : a * (x + 1) + b * (y + 1) = a * b := by linarith
  have h1 : a ∣ b * (y + 1) :=
    (Nat.dvd_add_right (dvd_mul_right a (x + 1))).mp (by rw [h']; exact dvd_mul_right a b)
  have h2 : b ∣ a * (x + 1) :=
    (Nat.dvd_add_left (dvd_mul_right b (y + 1))).mp (by rw [h']; exact dvd_mul_left b a)
  have h3 : a ≤ y + 1 := Nat.le_of_dvd (by omega) (hab.dvd_of_dvd_mul_left h1)
  have h4 : b ≤ x + 1 := Nat.le_of_dvd (by omega) (hab.symm.dvd_of_dvd_mul_left h2)
  have h5 : a * b ≤ a * (x + 1) := Nat.mul_le_mul_left a h4
  have h6 : 0 < b * (y + 1) := by positivity
  omega

/-!
# Conclusion
Subtraction was essential all along. With natural coefficients the combinations of $a$ and $b$ are no longer "all multiples of the gcd": $ab - a - b$ is missing. Closed under addition is weaker than closed under subtraction.

# On paper
Suppose $x, y \in \mathbb{N}$ satisfy $ax + by + a + b = ab$, that is
$$a(x + 1) + b(y + 1) = ab.$$
Since $a$ divides $ab$ and $a(x + 1)$, it divides $b(y + 1)$. As $\gcd(a, b) = 1$, $a \mid y + 1$. Since $y + 1 > 0$, this gives $y + 1 \ge a$. In the same way $b \mid a(x + 1)$, so $b \mid x + 1$ and $x + 1 \ge b$. Therefore
$$ab = a(x + 1) + b(y + 1) \ge ab + ba = 2ab,$$
which is impossible because $ab > 0$.
-/
