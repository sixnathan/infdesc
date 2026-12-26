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
id: gym-drills.sum-closed-form-quadratic-3-5-6
title: The sum of 3i^2 + 5i + 6 for i below n
difficulty: 1
tags: induction sums
needs: counting
---
-/

/-- For every natural number $n$, $6\sum_{i<n} (3i^2 + 5i + 6) = 6n^3 + 6n^2 + 24n$. -/
theorem drill_sum_closed_form_quadratic_3_5_6 (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (3 * i ^ 2 + 5 * i + 6) = 6 * n ^ 3 + 6 * n ^ 2 + 24 * n := by
  hint (hidden := true) "Induct on $n$. In the step, split off the last term of the sum."
  hint (hidden := true) "After `rw [Finset.sum_range_succ]` the goal is linear in the sum, so `linarith` with `ih` can finish it."
  hint (hidden := true) "Try `induction n with | zero => simp | succ k ih => ...`."
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith

/-!
# On paper
Write $S_n = \sum_{i<n} (3i^2 + 5i + 6)$; the claim says $6S_n = P(n)$ with $P(n) = 6n^3 + 6n^2 + 24n$. Induction on $n$. For $n = 0$: $S_0 = 0$ (empty sum) and $P(0) = 0$. Step: assume $6S_n = P(n)$. Then $6S_{n+1} = 6S_n + 6(3n^2 + 5n + 6) = P(n) + 6(3n^2 + 5n + 6)$. Expanding, $P(n+1) - P(n) = 18n^2 + 30n + 36$, which is exactly $6(3n^2 + 5n + 6)$. Hence $6S_{n+1} = P(n+1)$, completing the induction.
-/
