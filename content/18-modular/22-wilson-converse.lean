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
id: modular.wilson-converse
title: Wilson's theorem, the converse
new_theorems: Nat.eq_zero_of_zero_dvd
blocked_theorems: Nat.prime_iff_fac_equiv_neg_one Nat.prime_of_fac_equiv_neg_one
goal_form: intro hn h
---

# Intro

**Wilson's theorem.** An integer `n ≥ 2` is prime exactly when `n ∣ (n - 1)! + 1`. The forward
direction paired each of `1, …, p - 1` with its inverse modulo `p`. Now the converse.
-/

open scoped Nat

/-- If $n \ge 2$ and $n \mid (n-1)! + 1$, then $n$ is prime. -/
theorem modular_wilson_converse (n : ℕ) :
    2 ≤ n → n ∣ (n - 1)! + 1 → Nat.Prime n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hn h`."
  intro hn h
  hint "Describe primality through the divisors `m < n`."
  hint (hidden := true) "Try `rw [Nat.prime_def_lt]`, `refine ⟨hn, ?_⟩`, `intro m hm hmn`."
  rw [Nat.prime_def_lt]
  refine ⟨hn, ?_⟩
  intro m hm hmn
  hint "Plan: `m` divides `(n - 1)! + 1` and `(n - 1)!`, hence `1`."
  hint (hidden := true) "`m` divides `n`, which divides `(n - 1)! + 1`."
  hint (hidden := true) "Try `have h1 : m ∣ (n - 1)! + 1 := dvd_trans hmn h`."
  have h1 : m ∣ (n - 1)! + 1 := dvd_trans hmn h
  hint "Before showing `m ∣ (n - 1)!`, deal with `m = 0`."
  hint (hidden := true) "Try `rcases Nat.eq_zero_or_pos m with rfl | hm0`."
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · hint "`0 ∣ n` means `n = 0`: `Nat.eq_zero_of_zero_dvd`."
    hint (hidden := true) "Try `have := Nat.eq_zero_of_zero_dvd hmn`, then `omega`."
    have := Nat.eq_zero_of_zero_dvd hmn
    omega
  · hint "Now `m ∣ (n - 1)!`, because `0 < m ≤ n - 1`."
    hint (hidden := true) "Try `have h2 : m ∣ (n - 1)! := Nat.dvd_factorial hm0 (by omega)`, then `exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)`."
    have h2 : m ∣ (n - 1)! := Nat.dvd_factorial hm0 (by omega)
    exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)

/-!
# Conclusion

A perfect primality test in principle, and hopeless in practice: factorials grow far too fast.

> The book uses Exercise 7.3.37 instead: for composite `n > 4`, even `n ∣ (n - 1)!`.

# On paper

Since $n \ge 2$, it suffices to show that every divisor $m$ of $n$ with $m < n$ equals $1$. As
$m \mid n$ and $n \mid (n - 1)! + 1$, we get $m \mid (n - 1)! + 1$. Also $m \ne 0$, since $0$
divides only $0$ and $n \ne 0$. So $0 < m \le n - 1$, and therefore $m \mid (n - 1)!$. Then $m$
divides the difference $((n - 1)! + 1) - (n - 1)! = 1$, so $m = 1$. Hence $n$ is prime.
-/
