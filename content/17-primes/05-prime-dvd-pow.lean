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
id: primes.prime-dvd-pow
title: Primes and powers
new_theorems: pow_zero Nat.Prime.dvd_of_dvd_pow
disabled_theorems: Nat.Prime.dvd_of_dvd_pow
blocked_theorems: Prime.dvd_of_dvd_pow
---

# Intro

If a prime divides `a ^ n`, it divides `a`.

- `pow_zero a : a ^ 0 = 1` and `pow_succ a n : a ^ (n + 1) = a ^ n * a`.
- From now on Euclid's lemma is in your inventory as
  `Nat.Prime.dvd_mul hp : p ∣ m * n ↔ p ∣ m ∨ p ∣ n`.
-/

/-- If $p$ is prime and $p \mid a^n$ then $p \mid a$. -/
theorem primes_prime_dvd_pow (p a n : ℕ) (hp : Nat.Prime p) (h : p ∣ a ^ n) : p ∣ a := by
  hint "`a ^ n = a * a * ⋯ * a`. Which lemma peels off one factor at a time?"
  hint (hidden := true) "Euclid's lemma, once per factor: induct on `n`. Lean carries the
    hypothesis `h` along automatically."
  hint (hidden := true) "Try `induction n with | zero => … | succ n ih => …`: prove the case `0`,
    then the case `n + 1` assuming the case `n`."
  induction n with
  | zero =>
    hint "What is `a ^ 0`? Can a prime divide it?"
    hint (hidden := true) "Here `h : p ∣ a ^ 0`, that is `p ∣ 1`. That is impossible for a prime."
    hint (hidden := true) "`rw [pow_zero] at h`, then `have h1 := Nat.dvd_one.mp h`,
    `have h2 := hp.two_le` and `omega` (or `linarith`)."
    rw [pow_zero] at h
    have h1 := Nat.dvd_one.mp h
    have h2 := hp.two_le
    omega
  | succ n ih =>
    hint "Make the last factor of `a ^ (n + 1)` visible."
    hint (hidden := true) "Write `a ^ (n + 1)` as `a ^ n * a` and apply Euclid's lemma."
    hint (hidden := true) "`rw [pow_succ] at h`, then
    `rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'`."
    rw [pow_succ] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
    · exact ih h'
    · exact h'

/-!
# Conclusion

This is `Nat.Prime.dvd_of_dvd_pow`. For instance, since `3 ∤ 2`, no power of `2` is a
multiple of `3`.
-/
