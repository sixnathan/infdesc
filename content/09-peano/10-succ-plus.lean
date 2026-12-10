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
id: peano.succ-plus
title: Successor on the left
new_theorems: Peano.zero_plus
disabled_tactics: omega decide norm_num linarith nlinarith positivity simp unfold
---

# Intro

The equation `plus_succ` lets us move a successor out of the **second** argument. To move
one out of the first argument, we need induction again:

    plus (m + 1) n = plus m n + 1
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

/-- For all natural numbers $m, n$: $(m + 1) + n = (m + n) + 1$. -/
theorem Peano.succ_plus (m n : ℕ) : plus (m + 1) n = plus m n + 1 := by
  hint "Which argument does the definition of `plus` recurse on?"
  hint (hidden := true) "Use induction on `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "Both sides contain `plus _ 0`."
    hint (hidden := true) "Try `rw [plus_zero, plus_zero]`."
    rw [plus_zero, plus_zero]
  | succ k ih =>
    hint "Goal: `plus (m + 1) (k + 1) = plus m (k + 1) + 1`. Both sides have a successor in the
      second argument."
    hint (hidden := true) "Rewrite the left side with `plus_succ`, then `ih`, then deal with the
      right side."
    hint (hidden := true) "Try `rw [plus_succ, ih, plus_succ]`."
    rw [plus_succ, ih, plus_succ]

/-!
# Conclusion

From the next level on, `succ_plus` is in your inventory too. With `zero_plus` and `succ_plus` you know how `plus`
behaves in its *first* argument, which is exactly what is needed to swap the arguments
around.
-/
