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
id: induction.geometric
title: Powers of two
new_theorems: pow_succ
---

# Intro

Subtraction in `ℕ` is truncated (`2 - 5 = 0`), so $1 + 2 + \dots + 2^{n-1} = 2^n - 1$ is stated
with the $1$ moved across. New theorem:

```
pow_succ a n : a ^ (n + 1) = a ^ n * a
```
-/

/-- `sumBelow f n` is `f 0 + f 1 + ⋯ + f (n - 1)`, defined by recursion on `n`. -/
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBelow f n + f n

lemma sumBelow_zero (f : ℕ → ℕ) : sumBelow f 0 = 0 := rfl

lemma sumBelow_succ (f : ℕ → ℕ) (n : ℕ) : sumBelow f (n + 1) = sumBelow f n + f n := rfl

open Nat

/-- For every $n$: $\sum_{i=0}^{n-1} 2^i + 1 = 2^n$. -/
theorem induction_geometric (n : ℕ) : sumBelow (fun i => 2 ^ i) n + 1 = 2 ^ n := by
  hint "The statement is about every natural number `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "The left side contains an empty sum."
    hint (hidden := true) "Try `rw [sumBelow_zero]` and then `ring`."
    rw [sumBelow_zero]
    ring
  | succ k ih =>
    hint "Unfold both sides of the goal one step."
    hint (hidden := true) "`sumBelow_succ` on the left, `pow_succ` on the right."
    hint (hidden := true) "Try `rw [sumBelow_succ, pow_succ]`."
    rw [sumBelow_succ, pow_succ]
    hint "`rw [ih]` finds no match. Can the goal still follow from `ih`?"
    hint (hidden := true) "Linearly, treating `sumBelow …` and `2 ^ k` as unknowns."
    hint (hidden := true) "Try `linarith`."
    linarith

/-!
# Conclusion

A doubling argument: the sum so far is one less than $2^k$, and adding $2^k$ gives one less than $2^{k+1}$.

# On paper
By induction on $n$. For $n = 0$ the sum is empty and $0 + 1 = 1 = 2^0$. Suppose $\sum_{i=0}^{k-1} 2^i + 1 = 2^k$. Then
$$\sum_{i=0}^{k} 2^i + 1 = \Big(\sum_{i=0}^{k-1} 2^i + 1\Big) + 2^k = 2^k + 2^k = 2^{k+1},$$
which is the statement for $k+1$. By induction, it holds for every $n$.
-/
