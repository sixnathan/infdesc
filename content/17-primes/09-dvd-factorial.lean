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
id: primes.dvd-factorial
title: Factorials have many divisors
new_theorems: Nat.factorial_pos Nat.dvd_factorial
disabled_theorems: Nat.dvd_factorial
---

# Intro

Euclid's proof that there are infinitely many primes uses the number `n! + 1`. First we
need: every `m` with `1 ≤ m ≤ n` divides `n! = 1 * 2 * ⋯ * n`.

In Lean `n !` is `Nat.factorial n` (the notation needs `open scoped Nat`, already done
here), with `Nat.factorial_succ n : (n + 1)! = (n + 1) * n !`.
-/

open scoped Nat

/-- If $0 < m \le n$ then $m \mid n!$. -/
theorem primes_dvd_factorial (m n : ℕ) (hm : 0 < m) (h : m ≤ n) : m ∣ n ! := by
  hint "`n !` is defined one step at a time. How do you prove facts about such things?"
  hint (hidden := true) "Induct on `n`."
  hint (hidden := true) "Try `induction n with | zero => … | succ n ih => …`."
  induction n with
  | zero =>
    hint "Look at `hm` and `h` together."
    hint (hidden := true) "`m ≤ 0` and `0 < m` can't both hold: `omega`."
    omega
  | succ n ih =>
    hint "`(n + 1)! = (n + 1) * n !`. Which `m ≤ n + 1` are handled by `ih`, and which is not?"
    hint (hidden := true) "Unfold one step of the factorial, then split on whether `m = n + 1`."
    hint (hidden := true) "`rw [Nat.factorial_succ]`, then `by_cases hmn : m = n + 1`."
    rw [Nat.factorial_succ]
    by_cases hmn : m = n + 1
    · hint (hidden := true) "`rw [hmn]` and `exact dvd_mul_right (n + 1) n !`."
      rw [hmn]
      exact dvd_mul_right (n + 1) n !
    · hint "Now `m ≤ n`, so `ih` applies."
      hint (hidden := true) "`ih` gives `m ∣ n !`; then `m` divides any multiple of it."
      hint (hidden := true) "`have hmn' : m ≤ n := by omega`, then
      `exact (ih hmn').mul_left (n + 1)`."
      have hmn' : m ≤ n := by omega
      exact (ih hmn').mul_left (n + 1)

/-!
# Conclusion

This is `Nat.dvd_factorial : 0 < m → m ≤ n → m ∣ n !`. Also handy: `Nat.factorial_pos n :
0 < n !`.
-/
