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
id: primes.prime-odd
title: Odd primes
new_theorems: Nat.mod_two_eq_zero_or_one Nat.dvd_of_mod_eq_zero
---

# Intro

`2` is the only even prime. Equivalently: every prime other than `2` leaves remainder `1`
when divided by `2`.

Proof: the remainder is `0` or `1`. If it were `0`, then `2 ∣ p`, so `2 = 1` or `2 = p`;
both are ruled out.

You'll need `Nat.mod_two_eq_zero_or_one n : n % 2 = 0 ∨ n % 2 = 1` and
`Nat.dvd_of_mod_eq_zero : n % m = 0 → m ∣ n`.
-/

/-- Every prime $p \ne 2$ is odd. -/
theorem primes_prime_odd (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) : p % 2 = 1 := by
  hint "Split on the two possible remainders."
  hint (hidden := true) "`rcases Nat.mod_two_eq_zero_or_one p with h | h`."
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · hint "Remainder `0` is impossible. Derive `2 ∣ p` and apply primality."
    hint (hidden := true) "`rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h'`."
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · norm_num at h'
    · hint "Here `h' : 2 = p` contradicts `h2`."
      exact absurd h'.symm h2
  · exact h

/-!
# Conclusion

So every prime is `2` or odd. The same style of argument shows that a prime other than `3`
is not a multiple of `3`, and so on.
-/
