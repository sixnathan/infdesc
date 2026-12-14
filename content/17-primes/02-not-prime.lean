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

Primality says that a divisor of `p` is `1` or `p`. With `hp : Nat.Prime p` and
`hm : m ∣ p`, this term proves `m = 1 ∨ m = p`:

```
hp.eq_one_or_self_of_dvd m hm
```
-/

/-- $91$ is not prime. -/
theorem primes_not_prime : ¬ Nat.Prime 91 := by
  hint "A negation. Assume `91` is prime and find a contradiction."
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Is there a divisor of `91` other than `1` and `91`?"
  hint (hidden := true) "`91 = 7 * 13`. Record `7 ∣ 91`."
  hint (hidden := true) "Try `have h7 : 7 ∣ 91 := by norm_num`."
  have h7 : 7 ∣ 91 := by norm_num
  hint "What does primality of `91` say about `7`?"
  hint (hidden := true) "It gives `7 = 1 ∨ 7 = 91`. Both are false."
  hint (hidden := true) "Try `rcases h.eq_one_or_self_of_dvd 7 h7 with h' | h'`, then `norm_num at h'` in each case."
  rcases h.eq_one_or_self_of_dvd 7 h7 with h' | h'
  · norm_num at h'
  · norm_num at h'

/-!
# Conclusion

A number `n ≥ 2` that is not prime is *composite*: it has a divisor strictly between `1`
and `n`.

# On paper

Suppose for contradiction that $91$ is prime. Since $91 = 7 \cdot 13$, we have $7 \mid 91$, so
primality gives $7 = 1$ or $7 = 91$. Both are false, a contradiction. Hence $91$ is not prime.
-/
