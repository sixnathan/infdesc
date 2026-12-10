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
id: peano.zero-plus
title: Adding to zero
disabled_tactics: omega decide norm_num linarith nlinarith positivity simp unfold
---

# Intro

The definition of `plus` tells us at once that `plus m 0 = m`: adding zero **on the right**
does nothing. But what about adding zero on the left, `plus 0 n`? The definition recurses on
the *second* argument, so neither equation applies to `plus 0 n` directly.

You can put several rewrites in one `rw [a, b, c]`; they are done from left to right.
-/

/-- Addition built from the successor function, by recursion on the second argument:
`plus m 0 = m` and `plus m (n + 1) = plus m n + 1`. -/
def Peano.plus : ℕ → ℕ → ℕ
  | m, 0 => m
  | m, n + 1 => Peano.plus m n + 1

lemma Peano.plus_zero (m : ℕ) : Peano.plus m 0 = m := rfl

lemma Peano.plus_succ (m n : ℕ) : Peano.plus m (n + 1) = Peano.plus m n + 1 := rfl

open Peano

/-- For every natural number $n$, $0 + n = n$ (for the recursively defined addition). -/
theorem Peano.zero_plus (n : ℕ) : plus 0 n = n := by
  hint "Neither equation applies to `plus 0 n` directly. What can you do with `n`?"
  hint (hidden := true) "Use induction on `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "`plus 0 0 = 0` is an instance of one of the two equations."
    hint (hidden := true) "Try `rw [plus_zero]`."
    rw [plus_zero]
  | succ k ih =>
    hint "The goal is `plus 0 (k + 1) = k + 1`. Which equation applies to the left side?"
    hint (hidden := true) "Unwind the left side with `plus_succ`, then use `ih`."
    hint (hidden := true) "Try `rw [plus_succ, ih]`."
    rw [plus_succ, ih]

/-!
# Conclusion

This is your first theorem about `plus` that needed induction. It is now in your inventory as
`zero_plus`.

The base case was free, and the step was "unwind once, then use the induction hypothesis".
That pattern will come back again and again.
-/
