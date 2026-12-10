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
id: peano.plus-comm
title: Addition is commutative
new_theorems: Peano.succ_plus
disabled_tactics: omega decide norm_num linarith nlinarith positivity simp unfold
---

# Intro

Order doesn't matter when adding: `plus m n = plus n m`. We know this is true, but with our
home-made `plus` it needs a proof.
-/

/-- Addition built from the successor function, by recursion on the second argument:
`plus m 0 = m` and `plus m (n + 1) = plus m n + 1`. -/
def Peano.plus : ℕ → ℕ → ℕ
  | m, 0 => m
  | m, n + 1 => Peano.plus m n + 1

lemma Peano.plus_zero (m : ℕ) : Peano.plus m 0 = m := rfl

lemma Peano.plus_succ (m n : ℕ) : Peano.plus m (n + 1) = Peano.plus m n + 1 := rfl

open Peano

lemma Peano.zero_plus (n : ℕ) : plus 0 n = n := by
  induction n with
  | zero => rw [plus_zero]
  | succ k ih => rw [plus_succ, ih]

lemma Peano.succ_plus (m n : ℕ) : plus (m + 1) n = plus m n + 1 := by
  induction n with
  | zero => rw [plus_zero, plus_zero]
  | succ k ih => rw [plus_succ, ih, plus_succ]

/-- Addition is commutative: $m + n = n + m$. -/
theorem Peano.plus_comm (m n : ℕ) : plus m n = plus n m := by
  hint "Which variable should you induct on?"
  hint (hidden := true) "Induction on `n` again."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "Goal: `plus m 0 = plus 0 m`. Which facts do you know about adding `0`?"
    hint (hidden := true) "The left side is handled by the definition, the right side by
      `zero_plus`."
    hint (hidden := true) "Try `rw [plus_zero, zero_plus]`."
    rw [plus_zero, zero_plus]
  | succ k ih =>
    hint "Goal: `plus m (k + 1) = plus (k + 1) m`. Move the successors out on both sides."
    hint (hidden := true) "Use `plus_succ` on the left and `succ_plus` on the right, then `ih`."
    hint (hidden := true) "Try `rw [plus_succ, succ_plus, ih]`."
    rw [plus_succ, succ_plus, ih]

/-!
# Conclusion

Commutativity of addition, proved from nothing but Peano's axioms and a recursive definition.
It joins your inventory as `plus_comm` (in the boss level).
-/
