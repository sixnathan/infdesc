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
id: primes.not-prime
title: Ninety-one is not prime
new_theorems: Nat.Prime.eq_one_or_self_of_dvd Nat.Prime.two_le Nat.Prime.one_lt
disabled_tactics: decide tauto
---

# Intro

Is `91` prime? It looks like it might be, but `91 = 7 * 13`.

To refute `Nat.Prime 91`, assume it and use what primality gives you:

`Nat.Prime.eq_one_or_self_of_dvd : Nat.Prime p → ∀ m, m ∣ p → m = 1 ∨ m = p`.

With `h : Nat.Prime 91` you can write this as `h.eq_one_or_self_of_dvd 7 h7`, where
`h7 : 7 ∣ 91`.
-/

/-- $91$ is not prime. -/
theorem primes_not_prime : ¬ Nat.Prime 91 := by
  hint "Assume `91` is prime: `intro h`."
  intro h
  hint "Record that `7 ∣ 91`; `norm_num` can check it."
  hint (hidden := true) "`have h7 : 7 ∣ 91 := by norm_num`."
  have h7 : 7 ∣ 91 := by norm_num
  hint "Now `h.eq_one_or_self_of_dvd 7 h7` says `7 = 1 ∨ 7 = 91`. Both are false."
  hint (hidden := true) "`rcases h.eq_one_or_self_of_dvd 7 h7 with h' | h'`, then `norm_num at h'`
  in each case."
  rcases h.eq_one_or_self_of_dvd 7 h7 with h' | h'
  · norm_num at h'
  · norm_num at h'

/-!
# Conclusion

A number `n ≥ 2` that is not prime is called **composite**: it has a divisor strictly between
`1` and `n`.

Two more facts about any prime `p`, available from now on: `Nat.Prime.two_le : 2 ≤ p` and
`Nat.Prime.one_lt : 1 < p`.
-/
