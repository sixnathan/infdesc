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
id: gym-induction.sum-i-factorial
title: Telescoping factorials
difficulty: 2
tags: induction sums
---
-/

/-- For every $n$, $\sum_{i=0}^{n-1} i \cdot i! + 1 = n!$. -/
theorem gym_induction_sum_i_factorial (n : ℕ) : ∑ i ∈ Finset.range n, i * i.factorial + 1 = n.factorial := by
  hint (hidden := true) "Induct on $n$; in the step, $k \\cdot k! + k! = (k+1)!$. Move the $+1$ next to the old sum to use the hypothesis."
  hint (hidden := true) "Try `induction n with | zero => rfl | succ k ih => ...`."
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, Nat.factorial_succ]
    ring

/-!
# On paper
By induction on $n$. For $n = 0$: $0 + 1 = 0!$. Suppose $\sum_{i<k} i \cdot i! + 1 = k!$. Then
$$\sum_{i<k+1} i \cdot i! + 1 = k! + k \cdot k! = (k+1)\,k! = (k+1)!.$$
Directly: $i \cdot i! = (i+1)! - i!$, so the sum telescopes to $n! - 0!$.
-/
