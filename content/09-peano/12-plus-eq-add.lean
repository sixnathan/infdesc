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
id: peano.plus-eq-add
title: It was addition all along
disabled_tactics: omega decide norm_num linarith nlinarith positivity simp
---

# Intro

Lean's own `+` on `ℕ` is defined by the very same recursion as `plus`. So the two should
agree, and induction proves it:

    plus m n = m + n

In each case, after rewriting, you'll be left with a goal whose two sides are equal **by
definition** of Lean's `+`, such as `m = m + 0`. `rfl` checks such goals: it unfolds the
definitions until both sides look the same.
-/

/-- Addition built from the successor function, by recursion on the second argument:
`plus m 0 = m` and `plus m (n + 1) = plus m n + 1`. -/
def Peano.plus : ℕ → ℕ → ℕ
  | m, 0 => m
  | m, n + 1 => Peano.plus m n + 1

lemma Peano.plus_zero (m : ℕ) : Peano.plus m 0 = m := rfl

lemma Peano.plus_succ (m n : ℕ) : Peano.plus m (n + 1) = Peano.plus m n + 1 := rfl

open Peano

/-- The recursive `plus` agrees with Lean's addition on `ℕ`. -/
theorem Peano.plus_eq_add (m n : ℕ) : plus m n = m + n := by
  hint "Induction on `n`."
  induction n with
  | zero =>
    hint "Rewrite with `plus_zero`; what is left holds by definition, so `rfl` closes it."
    hint (hidden := true) "`rw [plus_zero]` and then `rfl`."
    rw [plus_zero]
    rfl
  | succ k ih =>
    hint "Unwind with `plus_succ` and use `ih`. The remaining goal `m + k + 1 = m + (k + 1)`
      holds by definition of `+`."
    hint (hidden := true) "`rw [plus_succ, ih]` and then `rfl`."
    rw [plus_succ, ih]
    rfl

/-!
# Conclusion

So Lean's `+` really is Peano's addition. From the next world on, we use `+`, `*` and
tactics like `ring` freely: their algebraic laws all come from proofs like the ones you just
wrote.
-/
