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
id: strong-induction.prime-factor
title: Every number has a prime factor
new_theorems: Nat.exists_dvd_of_not_prime2 dvd_trans
new_definitions: Nat.Prime
blocked_theorems: Nat.minFac_prime Nat.minFac_dvd
---

# Intro

Strong induction shines when the smaller case isn't `n - 1`, or any fixed distance back.

**Claim.** Every `n ≥ 2` has a prime factor.

* If `n` is prime, it is its own prime factor.
* If not, it has a divisor `m` with `2 ≤ m < n`. By the induction hypothesis, `m` has a prime
  factor `p`, and then `p ∣ m ∣ n`.

Two facts help:

    Nat.exists_dvd_of_not_prime2 : 2 ≤ n → ¬ Nat.Prime n → ∃ m, m ∣ n ∧ 2 ≤ m ∧ m < n
    dvd_trans : a ∣ b → b ∣ c → a ∣ c
-/

/-- Every natural number $n \geq 2$ is divisible by some prime. -/
theorem strong_prime_factor (n : ℕ) (hn : 2 ≤ n) : ∃ p, Nat.Prime p ∧ p ∣ n := by
  hint "Strong induction on `n`."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "Is `n` prime or not? `by_cases hp : Nat.Prime n`."
    by_cases hp : Nat.Prime n
    · hint (hidden := true) "`use n` (Lean can see that `n ∣ n`)."
      use n
    · hint "Get a proper divisor:
        `obtain ⟨m, hmn, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 hn hp`."
      obtain ⟨m, hmn, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 hn hp
      hint "Now apply `ih` to `m`."
      hint (hidden := true) "`obtain ⟨p, hp, hpm⟩ := ih m hmlt hm2`"
      obtain ⟨p, hp, hpm⟩ := ih m hmlt hm2
      hint (hidden := true) "`use p` and then `exact ⟨hp, dvd_trans hpm hmn⟩`."
      use p
      exact ⟨hp, dvd_trans hpm hmn⟩

/-!
# Conclusion

Repeating the argument on `n / p` shows that every `n ≥ 2` is a product of primes. You will
meet that theorem again in the Primes world.
-/
