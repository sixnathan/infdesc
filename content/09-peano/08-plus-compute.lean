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
disabled_tactics: rfl decide norm_num omega linarith nlinarith unfold simp tauto constructor
---

# Intro

**Definition.** The axioms say nothing about addition, so you define it by recursion on the
second argument:

```
plus m 0       = m
plus m (n + 1) = plus m n + 1
```

These equations are the theorems `plus_zero` and `plus_succ`. When a rewrite needs it, Lean
reads a numeral like `3` as `2 + 1`.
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
  hint (hidden := true) "Try `rw [plus_succ]`."
  rw [plus_succ]
  hint "The second argument is `0`. Which equation handles that?"
  hint (hidden := true) "Try `rw [plus_zero]`."
  rw [plus_zero]

/-!
# Conclusion

The `+ 1` in the definition is only "take the successor", so `plus` is built from the axioms alone. `rw` closed the goal itself: it tries `rfl` when it finishes.

# On paper

Write $s(n)$ for the successor of $n$, so $1 = s(0)$, $2 = s(1)$, $3 = s(2)$ and $4 = s(3)$. Addition is defined by $m + 0 = m$ and $m + s(n) = s(m + n)$. Using the second equation twice and then the first,
$$2 + 2 = 2 + s(1) = s(2 + 1) = s(2 + s(0)) = s(s(2 + 0)) = s(s(2)) = s(3) = 4.$$
-/
