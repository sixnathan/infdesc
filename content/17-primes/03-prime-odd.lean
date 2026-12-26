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
goal_form: intro hp h2
---

# Intro

`2` is the only even prime. Every other prime leaves remainder `1` on division by `2`. Two
new facts about remainders:

```
Nat.mod_two_eq_zero_or_one n : n % 2 = 0 ∨ n % 2 = 1
Nat.dvd_of_mod_eq_zero : n % m = 0 → m ∣ n
```
-/

/-- Every prime $p \ne 2$ is odd. -/
theorem primes_prime_odd (p : ℕ) :
    Nat.Prime p → p ≠ 2 → p % 2 = 1 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp h2`."
  intro hp h2
  hint "What can `p % 2` be?"
  hint (hidden := true) "Split on the two possible remainders."
  hint (hidden := true) "Try `rcases Nat.mod_two_eq_zero_or_one p with h | h`."
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · hint "Remainder `0` should be impossible. What would it say about `p`?"
    hint (hidden := true) "Get `2 ∣ p`, then apply primality."
    hint (hidden := true) "Try `rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h'`."
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · hint (hidden := true) "`h' : 2 = 1` is false. Try `norm_num at h'`."
      norm_num at h'
    · hint "Here `h' : 2 = p`. Which hypothesis does that contradict?"
      hint (hidden := true) "Try `exact absurd h'.symm h2`."
      exact absurd h'.symm h2
  · hint (hidden := true) "This is `h`. Try `exact h`."
    exact h

/-!
# On paper

The remainder of $p$ on division by $2$ is $0$ or $1$; we rule out $0$. If it were $0$, then
$2 \mid p$, and since $p$ is prime, $2 = 1$ or $2 = p$. The first is false and the second
contradicts $p \ne 2$. So the remainder is $1$, that is, $p$ is odd.
-/
