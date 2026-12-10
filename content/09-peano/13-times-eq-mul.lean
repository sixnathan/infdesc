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
id: peano.times-eq-mul
title: Multiplication by recursion
new_theorems: Peano.times_zero Peano.times_succ Peano.plus_eq_add
new_definitions: Peano.times
disabled_tactics: omega decide norm_num linarith nlinarith positivity simp unfold
---

# Intro

Multiplication is defined by recursion on top of addition: multiplying by `n + 1` means
multiplying by `n` and then adding one more `m`.

    times m 0       = 0
    times m (n + 1) = plus (times m n) m

The equations are the theorems `times_zero` and `times_succ`. The statement below says that
`times` agrees with Lean's `*`.
-/

/-- Addition built from the successor function, by recursion on the second argument:
`plus m 0 = m` and `plus m (n + 1) = plus m n + 1`. -/
def Peano.plus : ℕ → ℕ → ℕ
  | m, 0 => m
  | m, n + 1 => Peano.plus m n + 1

lemma Peano.plus_zero (m : ℕ) : Peano.plus m 0 = m := rfl

lemma Peano.plus_succ (m n : ℕ) : Peano.plus m (n + 1) = Peano.plus m n + 1 := rfl

open Peano

lemma Peano.plus_eq_add (m n : ℕ) : plus m n = m + n := by
  induction n with
  | zero => rw [plus_zero]; rfl
  | succ k ih => rw [plus_succ, ih]; rfl

/-- Multiplication, by recursion on the second argument:
`times m 0 = 0` and `times m (n + 1) = plus (times m n) m`. -/
def Peano.times : ℕ → ℕ → ℕ
  | _, 0 => 0
  | m, n + 1 => Peano.plus (Peano.times m n) m

lemma Peano.times_zero (m : ℕ) : Peano.times m 0 = 0 := rfl

lemma Peano.times_succ (m n : ℕ) : Peano.times m (n + 1) = Peano.plus (Peano.times m n) m := rfl

/-- The recursive `times` agrees with Lean's multiplication on `ℕ`. -/
theorem Peano.times_eq_mul (m n : ℕ) : times m n = m * n := by
  hint "This has the same shape as the last level."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "Simplify the left side with one of the equations for `times`."
    hint (hidden := true) "`times_zero` turns the left side into `0`; the right side `m * 0` is
      `0` by definition, so `rfl` finishes (or `ring`)."
    hint (hidden := true) "Try `rw [times_zero]` and then `rfl`."
    rw [times_zero]
    rfl
  | succ k ih =>
    hint "Unwind the left side. You will meet `plus` again, and you already know how to turn
      `plus` into `+`."
    hint (hidden := true) "Rewrite with `times_succ`, then `plus_eq_add`, then `ih`."
    hint (hidden := true) "Try `rw [times_succ, plus_eq_add, ih]`."
    rw [times_succ, plus_eq_add, ih]
    hint "Everything is now in terms of `+` and `*`: `m * k + m = m * (k + 1)`."
    hint (hidden := true) "Try `ring`."
    ring

/-!
# Conclusion

Addition and multiplication have both been rebuilt from the successor function. (Lean's `ring`
tactic can be trusted because Mathlib proves the ring laws for `ℕ` in essentially this way.)
-/
