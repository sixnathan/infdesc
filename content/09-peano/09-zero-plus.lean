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

`plus` recurses on its *second* argument, so adding zero on the right is free. Adding zero on
the left is not.

```
rw [h₁, h₂]
```

does several rewrites in one step, from left to right.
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
  hint "Neither equation applies to `plus 0 n`. What can you do with `n`?"
  hint (hidden := true) "Use induction on `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "`plus 0 0 = 0` is an instance of one of the equations."
    hint (hidden := true) "Try `rw [plus_zero]`."
    rw [plus_zero]
  | succ k ih =>
    hint "Which equation applies to the left side?"
    hint (hidden := true) "Unwind the left side with `plus_succ`, then use `ih`."
    hint (hidden := true) "Try `rw [plus_succ, ih]`."
    rw [plus_succ, ih]

/-!
# Conclusion

The base case was free, and the step was "unwind once, then use the induction hypothesis". Most proofs about `plus` look like this.

# On paper

Write $s(n)$ for the successor of $n$; addition satisfies $m + 0 = m$ and $m + s(n) = s(m + n)$. We use induction on $n$.

Base case: $0 + 0 = 0$ by the first equation.

Induction step: suppose $0 + k = k$. Then
$$0 + s(k) = s(0 + k) = s(k),$$
by the second equation and then the induction hypothesis.
-/
