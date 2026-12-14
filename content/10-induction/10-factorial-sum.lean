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
id: induction.factorial-sum
title: A telescoping sum
---

# Intro

A surprising identity, $\sum_{i=0}^{n-1} i \cdot i! = n! - 1$, stated with the $1$ moved across to avoid subtraction.
-/

/-- `sumBelow f n` is `f 0 + f 1 + ⋯ + f (n - 1)`, defined by recursion on `n`. -/
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBelow f n + f n

lemma sumBelow_zero (f : ℕ → ℕ) : sumBelow f 0 = 0 := rfl

lemma sumBelow_succ (f : ℕ → ℕ) (n : ℕ) : sumBelow f (n + 1) = sumBelow f n + f n := rfl

open Nat

/-- For every $n$: $\sum_{i=0}^{n-1} i \cdot i! + 1 = n!$. -/
theorem induction_factorial_sum (n : ℕ) : sumBelow (fun i => i * i !) n + 1 = n ! := by
  hint "The statement is about every natural number `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "Simplify both sides with the defining equations."
    hint (hidden := true) "`sumBelow_zero` for the sum, `factorial_zero` for `0 !`."
    hint (hidden := true) "Try `rw [sumBelow_zero, factorial_zero]`."
    rw [sumBelow_zero, factorial_zero]
  | succ k ih =>
    hint "Unfold both sides of the goal one step."
    hint (hidden := true) "`sumBelow_succ` on the left, `factorial_succ` on the right."
    hint (hidden := true) "Try `rw [sumBelow_succ, factorial_succ]`."
    rw [sumBelow_succ, factorial_succ]
    hint "Compare the goal with `ih`."
    hint (hidden := true) "Linear in `sumBelow …`, `k !` and `k * k !`."
    hint (hidden := true) "Try `linarith`."
    linarith

/-!
# Conclusion

Why *telescoping*? Since $i \cdot i! = (i+1)! - i!$, the sum $(1! - 0!) + (2! - 1!) + \dots + (n! - (n-1)!)$ collapses to $n! - 0!$.

# On paper
By induction on $n$. For $n = 0$ the sum is empty and $0 + 1 = 1 = 0!$. Suppose $\sum_{i=0}^{k-1} i \cdot i! + 1 = k!$. Then
$$\sum_{i=0}^{k} i \cdot i! + 1 = \Big(\sum_{i=0}^{k-1} i \cdot i! + 1\Big) + k \cdot k! = k! + k \cdot k! = (k+1) \cdot k! = (k+1)!,$$
which is the statement for $k+1$. By induction, it holds for every $n$.
-/
