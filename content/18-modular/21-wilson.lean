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
id: modular.wilson
title: Wilson's theorem
new_theorems: Finset.mul_prod_erase neg_ne_zero one_ne_zero Int.cast_neg
blocked_theorems: ZMod.wilsons_lemma ZMod.prod_Ico_one_prime Nat.prime_iff_fac_equiv_neg_one FiniteField.prod_univ_units_id_eq_neg_one
---

# Intro

**Wilson's theorem, the prime half.** If `p` is prime, then `(p - 1)! ≡ -1 (mod p)`, the book's
Exercise 7.3.39. Modulo `p`, the factors `1, …, p - 1` are exactly the nonzero classes. This
level provides that as `factorial_eq_prod_nonzero p`:

```
(((p - 1)! : ℤ) : ZMod p) = ∏ x ∈ Finset.univ.erase 0, x
```

Also new:

```
Finset.mul_prod_erase s f h : f a * ∏ x ∈ s.erase a, f x = ∏ x ∈ s, f x   -- h : a ∈ s
neg_ne_zero : -a ≠ 0 ↔ a ≠ 0
one_ne_zero : 1 ≠ 0
Int.cast_neg : ((-a : ℤ) : R) = -(a : R)
```
-/

open scoped Nat

/-- Modulo a prime $p$, $(p-1)!$ is the product of the nonzero classes. -/
theorem factorial_eq_prod_nonzero (p : ℕ) [Fact (Nat.Prime p)] :
    (((p - 1)! : ℤ) : ZMod p) = ∏ x ∈ Finset.univ.erase (0 : ZMod p), x := by
  have hp := (Fact.out : Nat.Prime p)
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast
  apply Finset.prod_nbij (fun k : ℕ => ((k + 1 : ℕ) : ZMod p))
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    rw [ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  · intro j hj k hk h
    simp only [Finset.coe_range, Set.mem_Iio] at hj hk
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro x hx
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and] at hx
    have h1 : x.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
    have h2 : x.val < p := ZMod.val_lt x
    refine ⟨x.val - 1, ?_, ?_⟩
    · simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · simp only
      rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
  · intro k _
    push_cast
    rfl

/-- Wilson: if $p$ is prime, then $(p-1)! \equiv -1 \pmod p$. -/
theorem modular_wilson (p : ℕ) [Fact (Nat.Prime p)] : ((p - 1)! : ℤ) ≡ -1 [ZMOD p] := by
  hint "Take the factor `-1` out; the rest pairs off to `1`."
  hint (hidden := true) "Move to `ZMod p`, then use `factorial_eq_prod_nonzero`."
  hint (hidden := true) "Try `rw [← ZMod.intCast_eq_intCast_iff, factorial_eq_prod_nonzero]`."
  rw [← ZMod.intCast_eq_intCast_iff, factorial_eq_prod_nonzero]
  hint "Tidy the casts on the right-hand side."
  hint (hidden := true) "Try `rw [Int.cast_neg, Int.cast_one]`."
  rw [Int.cast_neg, Int.cast_one]
  hint "To take `-1` out, it must be one of the factors."
  hint (hidden := true) "Try `have h : (-1 : ZMod p) ∈ Finset.univ.erase 0 := by`."
  have h : (-1 : ZMod p) ∈ Finset.univ.erase 0 := by
    hint "`-1 ≠ 0` in `ZMod p`, and every class is in `Finset.univ`."
    hint (hidden := true) "Try `rw [Finset.mem_erase]`, then `exact ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩`."
    rw [Finset.mem_erase]
    exact ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩
  hint "Take `-1` out of the product, then pair off the rest."
  hint (hidden := true) "`Finset.mul_prod_erase _ _ h`, then `prod_pairing_eq_one`."
  hint (hidden := true) "Try `rw [← Finset.mul_prod_erase _ _ h, prod_pairing_eq_one, mul_one]`."
  rw [← Finset.mul_prod_erase _ _ h, prod_pairing_eq_one, mul_one]

/-!
# Conclusion

For example `6! = 720 = 103 * 7 - 1 ≡ -1 (mod 7)`. With Fermat, the book's Example 7.3.40
finds `3 ^ 45 * 44! ≡ 16 * 23 ≡ 39 (mod 47)`.

# On paper

Work modulo $p$. The factors $1, 2, \ldots, p - 1$ of $(p - 1)!$ are distinct and nonzero modulo
$p$, so they are exactly the nonzero classes, each once. The class $-1$ is nonzero, so we may
pull it out of the product:
$$(p - 1)! \equiv (-1) \cdot \prod_{x \in S} x \equiv (-1) \cdot 1 = -1,$$
where $S$ is the set of classes other than $0$ and $-1$, whose product is $1$ by the previous
level.
-/
