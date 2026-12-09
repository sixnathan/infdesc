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
id: modular.fermat-alt
title: Fermat's little theorem, second version
blocked_theorems: Int.ModEq.pow_prime_eq_self ZMod.pow_card FiniteField.pow_card ZMod.pow_card_sub_one_eq_one ZMod.pow_card_sub_one Int.ModEq.pow_card_sub_one_eq_one Nat.ModEq.pow_card_sub_one_eq_one Nat.ModEq.pow_totient
---

# Intro

**Fermat's little theorem, alternative version.** If `p` is prime and `p ∤ a`, then
`a ^ (p - 1) ≡ 1 (mod p)`.

The book's proof: `p ∤ a` makes `a` coprime to `p`, so `a` has an inverse `u` modulo `p`.
Multiply `a ^ p ≡ a` by `u`:

`a ^ (p - 1) ≡ a ^ (p - 1) * (a * u) = a ^ p * u ≡ a * u ≡ 1`.

You have the tools from earlier: `Nat.Prime.coprime_iff_not_dvd` gives coprimality, and Bézout
in the form

`Nat.gcd_eq_gcd_ab p a : (Nat.gcd p a : ℤ) = p * Nat.gcdA p a + a * Nat.gcdB p a`

gives the inverse `u = Nat.gcdB p a`, as in the *Inverses modulo n* level.
-/

/-- If $p$ is prime and $p \nmid a$, then $a^{p-1} \equiv 1 \pmod p$. -/
theorem modular_fermat_alt (p : ℕ) (hp : Nat.Prime p) (a : ℕ) (ha : ¬ p ∣ a) :
    (a : ℤ) ^ (p - 1) ≡ 1 [ZMOD p] := by
  hint "First, `a` and `p` are coprime."
  hint (hidden := true) "`have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).mpr ha`."
  have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).mpr ha
  hint "Bézout: `have hb := Nat.gcd_eq_gcd_ab p a`. Then `rw [hc, Nat.cast_one] at hb` turns
  the gcd into `1` (`Nat.Coprime p a` means `Nat.gcd p a = 1`)."
  have hb := Nat.gcd_eq_gcd_ab p a
  rw [hc, Nat.cast_one] at hb
  hint "So `u = Nat.gcdB p a` is an inverse of `a`. Prove
  `have hu : (a : ℤ) * Nat.gcdB p a ≡ 1 [ZMOD p] := by`."
  have hu : (a : ℤ) * Nat.gcdB p a ≡ 1 [ZMOD p] := by
    hint "Convert to divisibility; the multiplier is `Nat.gcdA p a`."
    hint (hidden := true) "`rw [Int.modEq_iff_dvd]`, `use Nat.gcdA p a`, `linarith`."
    rw [Int.modEq_iff_dvd]
    use Nat.gcdA p a
    linarith
  hint "Now the chain from the introduction as a `calc`. To trade `a ^ (p - 1 + 1)` for
  `a ^ p`, rewrite with `Nat.sub_add_cancel hp.pos`, and `fermat_little p hp a` is
  `a ^ p ≡ a`."
  hint (hidden := true) "```
calc (a : ℤ) ^ (p - 1) = (a : ℤ) ^ (p - 1) * 1 := by ring
  _ ≡ (a : ℤ) ^ (p - 1) * (a * Nat.gcdB p a) [ZMOD p] := hu.symm.mul_left _
  _ = (a : ℤ) ^ (p - 1 + 1) * Nat.gcdB p a := by ring
  _ = (a : ℤ) ^ p * Nat.gcdB p a := by rw [Nat.sub_add_cancel hp.pos]
  _ ≡ a * Nat.gcdB p a [ZMOD p] := (fermat_little p hp a).mul_right _
  _ ≡ 1 [ZMOD p] := hu
```"
  calc (a : ℤ) ^ (p - 1) = (a : ℤ) ^ (p - 1) * 1 := by ring
    _ ≡ (a : ℤ) ^ (p - 1) * (a * Nat.gcdB p a) [ZMOD p] := hu.symm.mul_left _
    _ = (a : ℤ) ^ (p - 1 + 1) * Nat.gcdB p a := by ring
    _ = (a : ℤ) ^ p * Nat.gcdB p a := by rw [Nat.sub_add_cancel hp.pos]
    _ ≡ a * Nat.gcdB p a [ZMOD p] := (fermat_little p hp a).mul_right _
    _ ≡ 1 [ZMOD p] := hu

/-!
# Conclusion

This is the book's Corollary 7.3.23. It tames huge powers: `7 ∤ 2`, so `2 ^ 6 ≡ 1 (mod 7)`,
and as `1000 = 166 * 6 + 4`,

`2 ^ 1000 = (2 ^ 6) ^ 166 * 2 ^ 4 ≡ 2 ^ 4 = 16 ≡ 2 (mod 7)`.

The hypothesis that `p` is prime matters: `5 ^ 5 = 3125 ≡ 5 (mod 6)`, not `1`. Euler's
theorem, coming up, says what replaces `p - 1` for other moduli.
-/
