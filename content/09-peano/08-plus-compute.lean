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
id: peano.plus-compute
title: Addition by recursion
new_theorems: Peano.plus_zero Peano.plus_succ
new_definitions: Peano.plus
disabled_tactics: rfl decide norm_num omega linarith nlinarith unfold simp
---

# Intro

The axioms say nothing about addition. We have to *define* it, and the tool for that is
**recursion**: say what adding `0` does, and say how adding `n + 1` relates to adding `n`.

    plus m 0       = m
    plus m (n + 1) = plus m n + 1

Every `plus m n` can be worked out with these two equations, by unwinding `n` back to `0`.
They are available as theorems:

    plus_zero m   : plus m 0 = m
    plus_succ m n : plus m (n + 1) = plus m n + 1

(Their full names are `Peano.plus_zero` and `Peano.plus_succ`; the short names work here.)

Let's check that two plus two is four. Lean understands a numeral like `3` as `2 + 1` when a
rewrite needs it, so `rw [plus_succ]` can rewrite `plus m 3` as `plus m 2 + 1`.
-/

/-- Addition built from the successor function, by recursion on the second argument:
`plus m 0 = m` and `plus m (n + 1) = plus m n + 1`. -/
def Peano.plus : ℕ → ℕ → ℕ
  | m, 0 => m
  | m, n + 1 => Peano.plus m n + 1

lemma Peano.plus_zero (m : ℕ) : Peano.plus m 0 = m := rfl

lemma Peano.plus_succ (m n : ℕ) : Peano.plus m (n + 1) = Peano.plus m n + 1 := rfl

open Peano

/-- Using only the recursive definition: $2 + 2 = 4$. -/
theorem peano_plus_compute : plus 2 2 = 4 := by
  hint "Which of the two equations applies to `plus 2 2`?"
  hint (hidden := true) "The second argument `2` is `1 + 1`, so `plus_succ` unwinds it."
  hint (hidden := true) "Try `rw [plus_succ]`."
  rw [plus_succ]
  hint "Keep unwinding the second argument."
  hint (hidden := true) "Try `rw [plus_succ]` again."
  rw [plus_succ]
  hint "Now the second argument is `0`. Which equation handles that?"
  hint (hidden := true) "Try `rw [plus_zero]`."
  rw [plus_zero]

/-!
# Conclusion

You may notice that `rw` closed the goal on its own at the end: after the last rewrite the goal
was `2 + 1 + 1 = 4`, and `rw` always tries `rfl` when it finishes.

Here `+ 1` on the right is "take the successor", so this definition only uses the successor
function. It is our own addition, built from the axioms; for now we keep it apart from Lean's
`+`.
-/
