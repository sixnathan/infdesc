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
goal_form: intro hp a ha
---

# Intro

**Fermat's little theorem, alternative version.** If `p` is prime and `p ∤ a`, then
`a ^ (p - 1) ≡ 1 (mod p)`.

Since `p ∤ a`, Bézout gives an inverse `u` of `a` modulo `p`. Multiply Fermat's
`a ^ p ≡ a` by `u`.
-/

/-- If $p$ is prime and $p \nmid a$, then $a^{p-1} \equiv 1 \pmod p$. -/
theorem modular_fermat_alt (p : ℕ) :
    Nat.Prime p → ∀ a : ℕ, ¬ p ∣ a → (a : ℤ) ^ (p - 1) ≡ 1 [ZMOD p] := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp a ha`."
  intro hp a ha
  hint "First, `a` and `p` are coprime."
  hint (hidden := true) "`Nat.Prime.coprime_iff_not_dvd hp` turns `¬ p ∣ a` into coprimality."
  hint (hidden := true) "Try `have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).mpr ha`."
  have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).mpr ha
  hint "Bézout gives the inverse."
  hint (hidden := true) "`Nat.gcd_eq_gcd_ab p a` is Bézout's identity for `p` and `a`."
  hint (hidden := true) "Try `have hb := Nat.gcd_eq_gcd_ab p a`."
  have hb := Nat.gcd_eq_gcd_ab p a
  hint "`Nat.Coprime p a` means `Nat.gcd p a = 1`. Put that into `hb`."
  hint (hidden := true) "Try `rw [hc, Nat.cast_one] at hb`."
  rw [hc, Nat.cast_one] at hb
  hint "Which number in `hb` is an inverse of `a` modulo `p`?"
  hint (hidden := true) "`Nat.gcdB p a`. Try `have hu : (a : ℤ) * Nat.gcdB p a ≡ 1 [ZMOD p] := by`."
  have hu : (a : ℤ) * Nat.gcdB p a ≡ 1 [ZMOD p] := by
    hint "Convert to divisibility; the multiplier is `Nat.gcdA p a`."
    hint (hidden := true) "Try `rw [Int.modEq_iff_dvd]`, `use Nat.gcdA p a`, `linarith`."
    rw [Int.modEq_iff_dvd]
    use Nat.gcdA p a
    linarith
  hint "Multiply `a ^ (p - 1)` by `1 ≡ a * u`, then use `fermat_little p hp a`."
  hint (hidden := true) "In a `calc`, `Nat.sub_add_cancel hp.pos` turns `p - 1 + 1` into `p`."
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

The book's Corollary 7.3.23. It tames huge powers: `2 ^ 1000 = (2 ^ 6) ^ 166 * 2 ^ 4 ≡ 16 ≡ 2 (mod 7)`.
For composite moduli it fails: `5 ^ 5 ≡ 5 (mod 6)`.

# On paper

All congruences are modulo $p$. Since $p$ is prime and $p \nmid a$, $\gcd(p, a) = 1$, so by
Bézout's lemma $px + ay = 1$ for some integers $x, y$. Hence $ay \equiv 1$. Using this and
Fermat's little theorem $a^p \equiv a$ (note $(p - 1) + 1 = p$ as $p \ge 1$),
$$a^{p-1} \equiv a^{p-1} \cdot ay = a^p y \equiv ay \equiv 1.$$
-/
