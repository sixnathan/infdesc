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
id: primes.factorial-succ
title: Prime factors of n! + 1
new_theorems: Nat.Prime.pos
---

# Intro

Here is the heart of Euclid's argument: any prime factor `p` of `n! + 1` is bigger than `n`.

One new fact: `Nat.Prime.pos hp : 0 < p`.
-/

open scoped Nat

/-- If a prime $p$ divides $n! + 1$ then $p > n$. -/
theorem primes_factorial_succ (n p : ℕ) (hp : Nat.Prime p) (h : p ∣ n ! + 1) : n < p := by
  hint "Suppose not. What would go wrong if `p ≤ n`?"
  hint (hidden := true) "Argue by contradiction: `by_contra hc` gives `hc : ¬ n < p`. Turn it
    into `p ≤ n`."
  hint (hidden := true) "`by_contra hc`, then `have hc' : p ≤ n := by omega`."
  by_contra hc
  have hc' : p ≤ n := by omega
  hint "What did the previous level say about small numbers and `n !`?"
  hint (hidden := true) "`p ∣ n !`, by `Nat.dvd_factorial`."
  hint (hidden := true) "`have h1 : p ∣ n ! := Nat.dvd_factorial hp.pos hc'`."
  have h1 : p ∣ n ! := Nat.dvd_factorial hp.pos hc'
  hint "`p` divides both `n !` and `n ! + 1`. What else must it divide?"
  hint (hidden := true) "Strip `n !` off `h` with `Nat.dvd_add_right` to get `p ∣ 1`."
  hint (hidden := true) "`have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp h`."
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp h
  hint "Can a prime divide `1`?"
  hint (hidden := true) "No: `Nat.dvd_one` gives `p = 1`, but `p ≥ 2`."
  hint (hidden := true) "`have h3 := Nat.dvd_one.mp h2`, `have h4 := hp.two_le`, `omega`."
  have h3 := Nat.dvd_one.mp h2
  have h4 := hp.two_le
  omega

/-!
# Conclusion

One more step and Euclid's theorem falls.
-/
