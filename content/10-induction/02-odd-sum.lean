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
id: induction.odd-sum
title: Sums of odd numbers
new_theorems: sumBelow_zero
---

# Intro

$1$, $1 + 3 = 4$, $1 + 3 + 5 = 9$, $1 + 3 + 5 + 7 = 16$: the sums of odd numbers are squares.

This sum has `n` terms, so the base case is an empty sum:
`sumBelow_zero f : sumBelow f 0 = 0`.
-/

/-- `sumBelow f n` is `f 0 + f 1 + ⋯ + f (n - 1)`, defined by recursion on `n`. -/
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBelow f n + f n

lemma sumBelow_zero (f : ℕ → ℕ) : sumBelow f 0 = 0 := rfl

lemma sumBelow_succ (f : ℕ → ℕ) (n : ℕ) : sumBelow f (n + 1) = sumBelow f n + f n := rfl

open Nat

/-- The sum of the first $n$ odd numbers is $n^2$. -/
theorem induction_odd_sum (n : ℕ) : sumBelow (fun i => 2 * i + 1) n = n ^ 2 := by
  hint "Same method as the last level."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "The left side is an empty sum."
    hint (hidden := true) "After `sumBelow_zero`, `0 = 0 ^ 2` is a calculation."
    hint (hidden := true) "Try `rw [sumBelow_zero]` and then `ring`."
    rw [sumBelow_zero]
    ring
  | succ k ih =>
    hint "Make `ih` usable in the goal."
    hint (hidden := true) "Peel off the last term with `sumBelow_succ`, then use `ih`."
    hint (hidden := true) "Try `rw [sumBelow_succ, ih]` and then `ring`."
    rw [sumBelow_succ, ih]
    ring

/-!
# Conclusion

The picture: an $n \times n$ square grows into an $(n+1)\times(n+1)$ square by an L-shaped border of $2n + 1$ cells.

# On paper
By induction on $n$. For $n = 0$ the sum is empty, so it equals $0 = 0^2$. Suppose $\sum_{i=0}^{k-1} (2i+1) = k^2$. Then
$$\sum_{i=0}^{k} (2i+1) = k^2 + (2k+1) = (k+1)^2,$$
which is the statement for $k+1$. By induction, the sum of the first $n$ odd numbers is $n^2$ for every $n$.
-/
