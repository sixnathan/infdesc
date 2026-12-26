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
id: gym-var-2.cubes-with-twos
title: Cubes with coefficients
difficulty: 2
family: Descent
tags: descent primes number-theory
needs: strong-induction primes
---
-/

/-- If $a, b, c \in \mathbb{N}$ and $a^3 = 2b^3 + 4c^3$, then $a = b = c = 0$. -/
theorem gym_var2_cubes_with_twos :
    ∀ a b c : ℕ, a ^ 3 = 2 * b ^ 3 + 4 * c ^ 3 → a = 0 ∧ b = 0 ∧ c = 0 := by
  hint (hidden := true) "What does the equation say about the parity of a? Then about b? Then about c?"
  hint (hidden := true) "All three are even. Substitute a = 2a', b = 2b', c = 2c' and look at the equation you get. How often can you repeat this?"
  hint (hidden := true) "(a', b', c') solves the same equation and a' < a unless a = 0: strong induction on a, for all b and c."
  hint (hidden := true) "Try `intro a`, then `induction a using Nat.strong_induction_on with | _ a ih => ...`."
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b c h
    obtain ⟨x, rfl⟩ : 2 ∣ a :=
      Nat.prime_two.dvd_of_dvd_pow (n := 3) ⟨b ^ 3 + 2 * c ^ 3, by rw [h]; ring⟩
    have h1 : b ^ 3 = 2 * (2 * x ^ 3 - c ^ 3) := by
      have : 8 * x ^ 3 = 2 * b ^ 3 + 4 * c ^ 3 := by rw [← h]; ring
      omega
    obtain ⟨y, rfl⟩ : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow (Dvd.intro _ h1.symm)
    have h2 : c ^ 3 = 2 * (x ^ 3 - 2 * y ^ 3) := by
      have : 8 * x ^ 3 = 16 * y ^ 3 + 4 * c ^ 3 := by rw [show 8 * x ^ 3 = (2 * x) ^ 3 by ring, h]; ring
      omega
    obtain ⟨z, rfl⟩ : 2 ∣ c := Nat.prime_two.dvd_of_dvd_pow (Dvd.intro _ h2.symm)
    have h3 : x ^ 3 = 2 * y ^ 3 + 4 * z ^ 3 := by
      have : 8 * x ^ 3 = 8 * (2 * y ^ 3 + 4 * z ^ 3) := by
        rw [show 8 * x ^ 3 = (2 * x) ^ 3 by ring, h]; ring
      omega
    by_cases hx : x = 0
    · obtain rfl := hx
      have hy : y ^ 3 = 0 := by omega
      have hz : z ^ 3 = 0 := by omega
      have hy' : y = 0 := by exact pow_eq_zero_iff (by norm_num) |>.mp hy
      have hz' : z = 0 := by exact pow_eq_zero_iff (by norm_num) |>.mp hz
      omega
    · obtain ⟨h4, -, -⟩ := ih x (by omega) y z h3
      exact absurd h4 hx

/-!
# Conclusion
A solution produces a smaller solution, and natural numbers cannot shrink forever. Here the new solution satisfies the very same equation. The next problem takes away that luxury.

# On paper
Strong induction on $a$. Let $a^3 = 2b^3 + 4c^3$. The right side is even, so $a^3$ and hence $a$ is even: $a = 2x$. Then $8x^3 = 2b^3 + 4c^3$, so $b^3 = 4x^3 - 2c^3$ is even and $b = 2y$. Then $8x^3 = 16y^3 + 4c^3$, so $c^3 = 2x^3 - 4y^3$ is even and $c = 2z$. Substituting and dividing by $8$,
$$x^3 = 2y^3 + 4z^3.$$
If $x = 0$ then $y^3 = z^3 = 0$ (a sum of natural numbers is $0$ only if each is), so $a = b = c = 0$. If $x \ne 0$ then $x < 2x = a$, and the induction hypothesis applied to $(x, y, z)$ gives $x = 0$, a contradiction. So only the first case occurs.
-/
