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
id: gym-var-2.shuffling-residues
title: A formula that never repeats
difficulty: 2
family: Cancelling in a product
tags: modular divisibility number-theory
needs: modular
goal_form: intro h
---
-/

/-- The $2^k$ seats of a round table are numbered $0, 1, \dots, 2^k - 1$, and guest $n$ is sent to the seat whose number is the remainder of $n(2n + 1)$ modulo $2^k$. Two guests $x, y \in \mathbb{Z}$ are sent to the same seat, that is $x(2x + 1) \equiv y(2y + 1) \pmod{2^k}$, only if $x \equiv y \pmod{2^k}$. -/
theorem gym_var2_shuffling_residues (k : ℕ) (x y : ℤ) :
    x * (2 * x + 1) ≡ y * (2 * y + 1) [ZMOD 2 ^ k] → (2 : ℤ) ^ k ∣ x - y := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "The hypothesis says that 2^k divides a difference. Can you find x - y inside that difference? Useful for ℤ: `Int.dvd_of_dvd_mul_left_of_gcd_one : a ∣ b * c → Int.gcd a c = 1 → a ∣ b`; `Int.gcd_def a b : Int.gcd a b = Nat.gcd a.natAbs b.natAbs`, `Int.natAbs_pow n k : (n ^ k).natAbs = n.natAbs ^ k`, and `Nat.Coprime.pow_left k : Nat.Coprime m n → Nat.Coprime (m ^ k) n`."
  hint (hidden := true) "x(2x + 1) - y(2y + 1) = (x - y)(2x + 2y + 1). Look at the second factor."
  hint (hidden := true) "The second factor is odd, so it is coprime to 2^k."
  hint (hidden := true) "Try `have h1 := Int.modEq_iff_dvd.mp h.symm`. Then prove `Int.gcd (2 ^ k) (2 * x + 2 * y + 1) = 1`."
  have h1 : (2 : ℤ) ^ k ∣ x * (2 * x + 1) - y * (2 * y + 1) := Int.modEq_iff_dvd.mp h.symm
  rw [show x * (2 * x + 1) - y * (2 * y + 1) = (x - y) * (2 * x + 2 * y + 1) by ring] at h1
  have hc : Int.gcd (2 ^ k) (2 * x + 2 * y + 1) = 1 := by
    rw [Int.gcd_def, Int.natAbs_pow]
    apply Nat.Coprime.pow_left
    change Nat.Coprime 2 _
    rw [Nat.prime_two.coprime_iff_not_dvd]
    omega
  exact Int.dvd_of_dvd_mul_left_of_gcd_one h1 hc

/-!
# Conclusion
The product had to be found first: the difference of two values factors, with $x - y$ as one factor. The rest is as before: the other factor is coprime to the modulus and cancels. So any $2^k$ consecutive guests fill the table exactly.

# On paper
Same seat means $2^k$ divides
$$x(2x + 1) - y(2y + 1) = 2(x^2 - y^2) + (x - y) = (x - y)(2x + 2y + 1).$$
The second factor is odd. So it has no common divisor with $2^k$ except $\pm 1$, because every divisor of $2^k$ other than $\pm 1$ is even. Explicitly, $-(x + y) \cdot 2 + 1 \cdot (2x + 2y + 1) = 1$, so it is coprime to $2$ and hence to every power of $2$.

Since $2^k$ divides the product and is coprime to the second factor, it divides the first: $2^k \mid x - y$, i.e. $x \equiv y \pmod{2^k}$.
-/
