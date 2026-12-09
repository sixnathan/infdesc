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
id: modular.freshmans-dream
title: The freshman's dream
new_theorems: Finset.dvd_sum Finset.mem_Ioo
provides: true
blocked_theorems: add_pow_prime_eq exists_add_pow_prime_eq add_pow_char add_pow_char_of_commute Int.ModEq.pow_prime_eq_self ZMod.pow_card
---

# Intro

**Lemma.** If `p` is prime, then `(a + b) ^ p ≡ a ^ p + b ^ p (mod p)` for all integers `a`,
`b`. (Wrong over `ℤ`, true modulo `p`: hence the name.)

By the binomial theorem, `(a + b) ^ p` is `a ^ p + b ^ p` plus the middle terms
`C(p, k) * a ^ k * b ^ (p - k)` for `0 < k < p`. This level provides that expansion as
`binomial_split a b n hn`:

`(a + b) ^ n = a ^ n + b ^ n + ∑ k ∈ Finset.Ioo 0 n, (n.choose k : ℤ) * a ^ k * b ^ (n - k)`

where `Finset.Ioo 0 n` is the set of `k` with `0 < k < n`. Every middle term is a multiple of
`p` by the previous level, so their sum is too:

`Finset.dvd_sum : (∀ i ∈ s, a ∣ f i) → a ∣ ∑ i ∈ s, f i`.

To use a membership `hk : k ∈ Finset.Ioo 0 p`, rewrite it with
`Finset.mem_Ioo : a ∈ Finset.Ioo b c ↔ b < a ∧ a < c`.
-/

/-- The binomial theorem with the two end terms split off. -/
theorem binomial_split (a b : ℤ) (n : ℕ) (hn : 0 < n) :
    (a + b) ^ n = a ^ n + b ^ n + ∑ k ∈ Finset.Ioo 0 n, (n.choose k : ℤ) * a ^ k * b ^ (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ', ← Finset.Ico_add_one_left_eq_Ioo,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, pow_zero,
    Nat.cast_one, mul_one, one_mul, zero_add, add_tsub_cancel_right]
  have : ∀ k ∈ Finset.range m, a ^ (k + 1) * b ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : ℤ)
      = ((m + 1).choose (1 + k) : ℤ) * a ^ (1 + k) * b ^ (m + 1 - (1 + k)) := by
    intro k _
    rw [add_comm 1 k]
    ring
  rw [Finset.sum_congr rfl this]
  ring

/-- If $p$ is prime, then $(a+b)^p \equiv a^p + b^p \pmod p$. -/
theorem freshmans_dream (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) :
    (a + b) ^ p ≡ a ^ p + b ^ p [ZMOD p] := by
  hint "Expand with `rw [binomial_split a b p hp.pos]`, then turn the congruence into a
  divisibility."
  hint (hidden := true) "`rw [binomial_split a b p hp.pos, Int.modEq_iff_dvd]`."
  rw [binomial_split a b p hp.pos, Int.modEq_iff_dvd]
  hint "The key claim: `p` divides the sum of the middle terms. State it with `have h : (p : ℤ) ∣ ∑ k ∈ Finset.Ioo 0 p, (p.choose k : ℤ) * a ^ k * b ^ (p - k) := by`."
  have h : (p : ℤ) ∣ ∑ k ∈ Finset.Ioo 0 p, (p.choose k : ℤ) * a ^ k * b ^ (p - k) := by
    hint "It is enough that `p` divides every term: `apply Finset.dvd_sum`, then `intro k hk`."
    apply Finset.dvd_sum
    intro k hk
    hint "Unpack the membership: `rw [Finset.mem_Ioo] at hk`."
    rw [Finset.mem_Ioo] at hk
    hint "Get `p ∣ p.choose k` from `prime_dvd_choose`."
    hint (hidden := true) "`have hc : p ∣ p.choose k := prime_dvd_choose p k hp hk.1 hk.2`."
    have hc : p ∣ p.choose k := prime_dvd_choose p k hp hk.1 hk.2
    hint "The term is `↑(p.choose k) * a ^ k * b ^ (p - k)`. A divisor of a factor divides the
    product: `apply Dvd.dvd.mul_right` (twice)."
    apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_right
    hint "Finally move `hc` from `ℕ` to `ℤ`: `Int.natCast_dvd_natCast`."
    hint (hidden := true) "`exact Int.natCast_dvd_natCast.mpr hc`."
    exact Int.natCast_dvd_natCast.mpr hc
  hint "Unpack `h` and name the multiplier."
  hint (hidden := true) "`obtain ⟨c, hc⟩ := h`, `use -c`, `rw [hc]`, `ring`."
  obtain ⟨c, hc⟩ := h
  use -c
  rw [hc]
  ring

/-!
# Conclusion

This is the book's Lemma 7.3.21, now in your inventory as `freshmans_dream`. For example,
`(1 + 1) ^ 5 = 32 ≡ 2 = 1 ^ 5 + 1 ^ 5 (mod 5)`, while modulo `4` (not prime)
`(1 + 1) ^ 4 = 16 ≡ 0`, not `2`.
-/
