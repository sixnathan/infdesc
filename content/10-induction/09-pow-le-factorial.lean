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

Factorials grow faster than powers.

`nlinarith` extends `linarith`: it also multiplies hypotheses together, so it proves some
non-linear inequalities.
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
    hint "Make the two sides of `ih` appear in the goal."
    hint (hidden := true) "Rewrite with `factorial_succ` and `pow_succ`."
    hint (hidden := true) "Try `rw [factorial_succ, pow_succ]`."
    rw [factorial_succ, pow_succ]
    hint "How does the goal follow from `ih`?"
    hint (hidden := true) "Multiply `ih` by `2 ≤ k + 2`. That is non-linear."
    hint (hidden := true) "Try `nlinarith`."
    nlinarith

/-!
# Conclusion

`nlinarith` found the product of `ih` with `2 ≤ k + 2`. When it fails, give it the product you have in mind: `nlinarith [mul_le_mul ...]`.

# On paper
By induction on $n$. For $n = 0$, $2^0 = 1 = 1!$. Suppose $2^k \le (k+1)!$. Since $2 \le k + 2$,
$$2^{k+1} = 2 \cdot 2^k \le 2 \cdot (k+1)! \le (k+2) \cdot (k+1)! = (k+2)!,$$
which is the statement for $k+1$. By induction, $2^n \le (n+1)!$ for every $n$.
-/
