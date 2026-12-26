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
goal_form: intro hp h
---

# Intro

This is the heart of Euclid's argument. One new fact:

```
Nat.Prime.pos hp : 0 < p
```
-/

open scoped Nat

/-- If a prime $p$ divides $n! + 1$ then $p > n$. -/
theorem primes_factorial_succ (n p : ℕ) :
    Nat.Prime p → p ∣ n ! + 1 → n < p := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp h`."
  intro hp h
  hint "Suppose `p ≤ n`. What goes wrong?"
  hint (hidden := true) "Argue by contradiction, then turn `¬ n < p` into `p ≤ n`."
  hint (hidden := true) "Try `by_contra hc`, then `have hc' : p ≤ n := by omega`."
  by_contra hc
  have hc' : p ≤ n := by omega
  hint "What did the last level say about `n !`?"
  hint (hidden := true) "`p ∣ n !`, by `Nat.dvd_factorial`."
  hint (hidden := true) "Try `have h1 : p ∣ n ! := Nat.dvd_factorial hp.pos hc'`."
  have h1 : p ∣ n ! := Nat.dvd_factorial hp.pos hc'
  hint "`p` divides `n !` and `n ! + 1`. What else must it divide?"
  hint (hidden := true) "Strip `n !` with `Nat.dvd_add_right` to get `p ∣ 1`."
  hint (hidden := true) "Try `have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp h`."
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp h
  hint "Can a prime divide `1`?"
  hint (hidden := true) "No. It would give `p = 1`, but `p ≥ 2`."
  hint (hidden := true) "Try `have h3 := Nat.dvd_one.mp h2`, `have h4 := hp.two_le` and `omega`."
  have h3 := Nat.dvd_one.mp h2
  have h4 := hp.two_le
  omega

/-!
# On paper

Suppose for contradiction that $p \le n$. Since $0 < p \le n$, the previous result gives
$p \mid n!$. But $p \mid n! + 1$ as well, so $p$ divides the difference $(n! + 1) - n! = 1$. Then
$p = 1$, contradicting $p \ge 2$. Hence $n < p$.
-/
