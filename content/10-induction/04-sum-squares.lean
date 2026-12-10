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
id: induction.sum-squares
title: Sums of squares
---

# Intro

Sums of squares need more algebra:

$$6\sum_{i=0}^{n} i^2 = n(n+1)(2n+1).$$

You have all the tools you need.
-/

/-- `sumBelow f n` is `f 0 + f 1 + ⋯ + f (n - 1)`, defined by recursion on `n`. -/
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBelow f n + f n

lemma sumBelow_zero (f : ℕ → ℕ) : sumBelow f 0 = 0 := rfl

lemma sumBelow_succ (f : ℕ → ℕ) (n : ℕ) : sumBelow f (n + 1) = sumBelow f n + f n := rfl

open Nat

/-- For every $n$: $6\sum_{i=0}^{n} i^2 = n(n+1)(2n+1)$. -/
theorem induction_sum_squares (n : ℕ) : 6 * sumBelow (fun i => i ^ 2) (n + 1) = n * (n + 1) * (2 * n + 1) := by
  hint "This has the same shape as the first level of this world."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`. The base
    case can be calculated with `rfl`."
  induction n with
  | zero => rfl
  | succ k ih =>
    hint "Proceed as in the first level of this world."
    hint (hidden := true) "`sumBelow_succ`, then `mul_add`, then `ih`, then `ring`."
    hint (hidden := true) "Try `rw [sumBelow_succ, mul_add, ih]` and then `ring`."
    rw [sumBelow_succ, mul_add, ih]
    ring

/-!
# Conclusion

Notice how little thought the induction step needs once the pattern is clear. The hard part
of such formulas is *finding* them; induction is only how you check them.
-/
