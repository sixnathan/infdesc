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
---

# Intro

**Wilson's theorem.** An integer `n ≥ 2` is prime exactly when `(n - 1)! ≡ -1 (mod n)`, that
is, when `n ∣ (n - 1)! + 1`.

You proved the forward direction by pairing each number in `1, …, p - 1` with its inverse
modulo `p`. The converse is easier: if `n` is not prime, it has a divisor `m` with
`1 < m < n`; then `m ∣ (n - 1)!`, so `m` can't also divide `(n - 1)! + 1`. (The book argues
via its Exercise 7.3.37 instead: for composite `n > 4`, even `n ∣ (n - 1)!`.)

Strategy: rewrite with `Nat.prime_def_lt`. For a divisor `m < n`, show `m ∣ (n - 1)! + 1`
and `m ∣ (n - 1)!`, hence `m ∣ 1`. Watch out for `m = 0` (then `0 ∣ n` forces `n = 0`).
-/

open scoped Nat

/-- If $n \ge 2$ and $n \mid (n-1)! + 1$, then $n$ is prime. -/
theorem modular_wilson_converse (n : ℕ) (hn : 2 ≤ n) (h : n ∣ (n - 1)! + 1) :
    Nat.Prime n := by
  hint "Start with `rw [Nat.prime_def_lt]` and `refine ⟨hn, ?_⟩`."
  rw [Nat.prime_def_lt]
  refine ⟨hn, ?_⟩
  intro m hm hmn
  hint "`m` divides `n`, which divides `(n - 1)! + 1`."
  hint (hidden := true) "`have h1 : m ∣ (n - 1)! + 1 := dvd_trans hmn h`."
  have h1 : m ∣ (n - 1)! + 1 := dvd_trans hmn h
  hint "Deal with `m = 0` separately."
  hint (hidden := true) "`rcases Nat.eq_zero_or_pos m with rfl | hm0`."
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · hint "`0 ∣ n` means `n = 0`: `Nat.eq_zero_of_zero_dvd`."
    hint (hidden := true) "`have := Nat.eq_zero_of_zero_dvd hmn`, then `omega`."
    have := Nat.eq_zero_of_zero_dvd hmn
    omega
  · hint "Now `m ∣ (n - 1)!` because `0 < m ≤ n - 1`."
    hint (hidden := true) "`have h2 : m ∣ (n - 1)! := Nat.dvd_factorial hm0 (by omega)`, then
    `exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)`."
    have h2 : m ∣ (n - 1)! := Nat.dvd_factorial hm0 (by omega)
    exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)

/-!
# Conclusion

For example `4 ∤ 3! + 1 = 7`, while `5 ∣ 4! + 1 = 25` and `7 ∣ 6! + 1 = 721`.
Wilson's theorem is a perfect primality test in principle, and a hopeless one in practice:
factorials grow far too fast.
-/
