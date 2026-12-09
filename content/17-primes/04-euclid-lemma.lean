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
id: primes.euclid-lemma
title: Euclid's lemma
new_theorems: Nat.Prime.coprime_iff_not_dvd Nat.Prime.dvd_mul
disabled_theorems: Nat.Prime.dvd_mul
blocked_theorems: Nat.Prime.dvd_or_dvd Prime.dvd_or_dvd Prime.dvd_mul
---

# Intro

**Euclid's lemma.** If a prime `p` divides a product `a * b`, then `p ∣ a` or `p ∣ b`.

Proof: if `p ∣ a`, done. Otherwise `p` and `a` are coprime, because the only divisors of `p`
are `1` and `p`. Then the coprime-cancellation lemma from the Division world gives `p ∣ b`.

- `Nat.Prime.coprime_iff_not_dvd hp : Nat.Coprime p n ↔ ¬ p ∣ n`
- `Nat.Coprime.dvd_of_dvd_mul_left : Nat.Coprime k m → k ∣ m * n → k ∣ n`
-/

/-- If $p$ is prime and $p \mid ab$ then $p \mid a$ or $p \mid b$. -/
theorem primes_euclid_lemma (p a b : ℕ) (hp : Nat.Prime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  hint "Excluded middle: `by_cases ha : p ∣ a`."
  by_cases ha : p ∣ a
  · left
    exact ha
  · right
    hint "First show `Nat.Coprime p a`."
    hint (hidden := true) "`have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).mpr ha`."
    have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).mpr ha
    hint (hidden := true) "`exact Nat.Coprime.dvd_of_dvd_mul_left hc h`."
    exact Nat.Coprime.dvd_of_dvd_mul_left hc h

/-!
# Conclusion

In the library: `Nat.Prime.dvd_mul hp : p ∣ m * n ↔ p ∣ m ∨ p ∣ n`.

Euclid's lemma is what makes primes special. The number `6` divides `2 * 3` but divides
neither factor; a prime can never do that.
-/
