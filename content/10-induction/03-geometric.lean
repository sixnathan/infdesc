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

$1 + 2 + 4 + \dots + 2^{n-1} = 2^n - 1$. Subtraction in `ℕ` is truncated (`2 - 5 = 0`), so
we avoid it and prove

$$\sum_{i=0}^{n-1} 2^i + 1 = 2^n.$$

Sometimes the induction hypothesis doesn't appear as a neat subterm you can `rw`. Then hand it
to `linarith`, which combines hypotheses linearly. It needs to know that
`2 ^ (k + 1) = 2 ^ k * 2`; that is

    pow_succ a n : a ^ (n + 1) = a ^ n * a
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
  hint "Induction on `n`."
  induction n with
  | zero =>
    hint (hidden := true) "`rw [sumBelow_zero]` and then `ring`."
    rw [sumBelow_zero]
    ring
  | succ k ih =>
    hint "Peel off the last term with `sumBelow_succ`, and rewrite `2 ^ (k + 1)` with
      `pow_succ`."
    rw [sumBelow_succ, pow_succ]
    hint "Now `ih : sumBelow (fun i => 2 ^ i) k + 1 = 2 ^ k` isn't literally inside the goal, but the
      goal follows from it by linear arithmetic."
    hint (hidden := true) "`linarith`"
    linarith

/-!
# Conclusion

A doubling argument in one line: the sum so far is one less than $2^k$, and adding $2^k$
gives one less than $2^{k+1}$.
-/
