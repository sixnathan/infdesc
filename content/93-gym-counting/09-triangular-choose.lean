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
id: gym-counting.triangular-choose
title: Triangular numbers
difficulty: 2
tags: binomial induction
needs: counting
---
-/

open Finset

/-- For all $n$: $\sum_{i=0}^{n} i = \binom{n+1}{2}$. -/
theorem gym_triangular_choose (n : ℕ) : ∑ i ∈ range (n + 1), i = (n + 1).choose 2 := by
  hint (hidden := true) "Induct on $n$. In the step, Pascal's rule splits $\\binom{n+2}{2}$ into $\\binom{n+1}{1} + \\binom{n+1}{2}$."
  hint (hidden := true) "Use `Finset.sum_range_succ`, `Nat.choose_succ_succ' (n + 1) 1` and `Nat.choose_one_right`."
  hint (hidden := true) "Try `induction n with`, then `| zero => rfl` and `| succ n ih => ...`."
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]
    ring

/-!
# On paper
Bijectively: the 2-element subsets $\{i, j\}$ of $\{0, \ldots, n\}$ with $i < j$ number $j$ for
each larger element $j$, so there are $\sum_{j=0}^{n} j$ of them, and there are
$\binom{n+1}{2}$ of them. By induction instead: $n = 0$ gives $0 = 0$, and if the formula holds
for $n$ then $\sum_{i=0}^{n+1} i = \binom{n+1}{2} + (n+1) = \binom{n+1}{2} + \binom{n+1}{1}
= \binom{n+2}{2}$ by Pascal's rule.
-/
