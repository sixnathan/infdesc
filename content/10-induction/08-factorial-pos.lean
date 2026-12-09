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
id: induction.factorial-pos
title: Factorials
new_theorems: Nat.factorial_zero Nat.factorial_succ Nat.mul_pos
new_definitions: Nat.factorial
disabled_tactics: positivity decide
---

# Intro

The **factorial** is defined by recursion:

$$0! = 1, \qquad (n+1)! = (n+1) \cdot n!.$$

In Lean, `n !` (with a space before `!`) is `Nat.factorial n`, and the two equations are
`Nat.factorial_zero` and `Nat.factorial_succ`.

Show that every factorial is positive. You'll want

    Nat.mul_pos : 0 < m → 0 < n → 0 < m * n

To use it, `apply Nat.mul_pos` leaves two goals, one for each factor.
-/

open Nat

/-- For every $n$, $n! > 0$. -/
theorem induction_factorial_pos (n : ℕ) : 0 < n ! := by
  hint "Induction on `n`."
  induction n with
  | zero =>
    hint "Rewrite with `factorial_zero`, then it's `0 < 1`."
    hint (hidden := true) "`rw [factorial_zero]` and then `norm_num`."
    rw [factorial_zero]
    norm_num
  | succ k ih =>
    hint "Rewrite with `factorial_succ` to see the product."
    rw [factorial_succ]
    hint "A product of positive numbers is positive: `apply Nat.mul_pos`."
    apply Nat.mul_pos
    · hint "`0 < k + 1` holds for every natural `k`."
      hint (hidden := true) "`omega` or `linarith`."
      omega
    · hint (hidden := true) "`exact ih`"
      exact ih

/-!
# Conclusion

`positivity` would have proved this in one step: it knows that factorials are positive.
Behind the scenes it relies on a proof like yours.
-/
