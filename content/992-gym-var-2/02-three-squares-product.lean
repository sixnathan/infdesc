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
id: gym-var-2.three-squares-product
title: Three squares and a product
difficulty: 3
family: Descent
tags: descent modular number-theory
needs: modular
---
-/

/-- If $x, y, z \in \mathbb{N}$ and $x^2 + y^2 + z^2 = 2xyz$, then $x = y = z = 0$. -/
theorem gym_var2_three_squares_product :
    ∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 2 * (x * y * z) → x = 0 ∧ y = 0 ∧ z = 0 := by
  hint (hidden := true) "Can exactly one, two or three of the numbers be odd? Compare both sides modulo 2 and modulo 4. Useful: `ZMod.natCast_eq_zero_iff a n : ((a : ℕ) : ZMod n) = 0 ↔ n ∣ a`; from `h : a = b` in ℕ, `have h4 : ((a : ℕ) : ZMod 4) = ((b : ℕ) : ZMod 4) := by rw [h]` and `push_cast at h4` move an equation into `ZMod 4`."
  hint (hidden := true) "All three are even. Halve them: which equation do the halves satisfy? It is not the original one, so prove something about a whole family of equations."
  hint (hidden := true) "Claim: for every k, x² + y² + z² = 2^(k+1)·xyz forces x = y = z = 0. Halving turns k into k + 1 and x into x/2, so use strong induction on x, for all k, y, z."
  hint (hidden := true) "Try `have key : ∀ x k y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 2 * (2 ^ k * (x * y * z)) → x = 0 ∧ y = 0 ∧ z = 0`. For the parities, `decide` settles statements about all elements of `ZMod 4`."
  have parity : ∀ t x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 2 * (t * (x * y * z)) →
      2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
    intro t x y z h
    have h4 : ∀ t x y z : ZMod 4, x ^ 2 + y ^ 2 + z ^ 2 = 2 * (t * (x * y * z)) →
        2 * x = 0 ∧ 2 * y = 0 ∧ 2 * z = 0 := by decide
    have back : ∀ u : ℕ, 2 * (u : ZMod 4) = 0 → 2 ∣ u := by
      intro u hu
      have : ((2 * u : ℕ) : ZMod 4) = 0 := by push_cast; exact hu
      rw [ZMod.natCast_eq_zero_iff] at this
      omega
    have hc : ((x ^ 2 + y ^ 2 + z ^ 2 : ℕ) : ZMod 4) = ((2 * (t * (x * y * z)) : ℕ) : ZMod 4) := by
      rw [h]
    push_cast at hc
    obtain ⟨hx, hy, hz⟩ := h4 t x y z hc
    exact ⟨back x hx, back y hy, back z hz⟩
  have key : ∀ x k y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 2 * (2 ^ k * (x * y * z)) →
      x = 0 ∧ y = 0 ∧ z = 0 := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro k y z h
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ := parity _ _ _ _ h
      have h' : a ^ 2 + b ^ 2 + c ^ 2 = 2 * (2 ^ (k + 1) * (a * b * c)) := by
        have : 4 * (a ^ 2 + b ^ 2 + c ^ 2) = 4 * (2 * (2 ^ (k + 1) * (a * b * c))) := by
          rw [show 4 * (a ^ 2 + b ^ 2 + c ^ 2) = (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 by ring, h]
          ring
        omega
      by_cases ha : a = 0
      · obtain rfl := ha
        have hb : b = 0 := by nlinarith
        have hc : c = 0 := by nlinarith
        omega
      · exact absurd (ih a (by omega) (k + 1) b c h').1 ha
  intro x y z h
  exact key x 0 y z (by rw [h]; ring)

/-!
# Conclusion
Same shrinking by halves, but the halves solve a *different* equation. The cure was to prove the claim for a family of equations closed under halving: the descent needs a statement that reproduces itself.

# On paper
We prove, by strong induction on $x$: for all $k, y, z \in \mathbb{N}$, if $x^2 + y^2 + z^2 = 2^{k+1}xyz$ then $x = y = z = 0$. The problem is $k = 0$.

*All three are even.* The right side is even, so the number of odd ones among $x, y, z$ is $0$ or $2$. If two are odd and one even, the left side is $1 + 1 + 0 = 2$ modulo $4$, while the right side is divisible by $2 \cdot 2 = 4$ because $xyz$ is even. Contradiction.

*Descent.* Write $x = 2a$, $y = 2b$, $z = 2c$. Then $4(a^2 + b^2 + c^2) = 2^{k+1} \cdot 8abc$, so $a^2 + b^2 + c^2 = 2^{(k+1)+1}abc$. If $a = 0$, then $b^2 + c^2 = 0$, so $b = c = 0$ and we are done. If $a \neq 0$, then $a < x$ and the induction hypothesis (with $k + 1$) gives $a = 0$, a contradiction.
-/
