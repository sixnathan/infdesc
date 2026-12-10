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
id: induction.pow-le-factorial
title: Factorials beat powers
---

# Intro

Factorials grow faster than powers: $2^n \le (n+1)!$.

`nlinarith` is `linarith`'s big brother: it also tries multiplying hypotheses together, so it
can prove some non-linear inequalities.
-/

open Nat

/-- For every $n$: $2^n \le (n+1)!$. -/
theorem induction_pow_le_factorial (n : ℕ) : 2 ^ n ≤ (n + 1) ! := by
  hint "The statement is about every natural number `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "Calculate both sides."
    hint (hidden := true) "Unfold the factorial with `factorial_succ` and `factorial_zero`."
    hint (hidden := true) "Try `rw [factorial_succ, factorial_zero]` and then `norm_num`."
    rw [factorial_succ, factorial_zero]
    norm_num
  | succ k ih =>
    hint "Make `(k + 1) !` and `2 ^ k`, the two sides of `ih`, appear in the goal."
    hint (hidden := true) "Rewrite with `factorial_succ` and `pow_succ`."
    hint (hidden := true) "Try `rw [factorial_succ, pow_succ]`."
    rw [factorial_succ, pow_succ]
    hint "The goal is `2 ^ k * 2 ≤ (k + 1 + 1) * (k + 1) !`. How does it follow from `ih`?"
    hint (hidden := true) "Informally: `2 ^ k * 2 ≤ (k + 1) ! * 2 ≤ (k + 1) ! * (k + 2)`. That
      multiplies two inequalities, which is non-linear."
    hint (hidden := true) "Try `nlinarith`."
    nlinarith

/-!
# Conclusion

`nlinarith` found the product of `ih` with `2 ≤ k + 2`. If it ever fails, you can help it by
listing the product you have in mind, e.g. `nlinarith [mul_le_mul ...]`.
-/
