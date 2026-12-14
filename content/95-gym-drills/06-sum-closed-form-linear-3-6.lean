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
id: gym-drills.sum-closed-form-linear-3-6
title: The sum of 3i + 6 for i below n
difficulty: 1
tags: induction sums
---
-/

/-- For every natural number $n$, $2\sum_{i<n} (3i + 6) = 3n^2 + 9n$. -/
theorem drill_sum_closed_form_linear_3_6 (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (3 * i + 6) = 3 * n ^ 2 + 9 * n := by
  hint (hidden := true) "Induct on $n$. In the step, split off the last term of the sum."
  hint (hidden := true) "After `rw [Finset.sum_range_succ]` the goal is linear in the sum, so `linarith` can finish it."
  hint (hidden := true) "Try `induction n with | zero => simp | succ k ih => ...`."
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith

/-!
# On paper
Write $S_n = \sum_{i<n} (3i + 6)$; the claim says $2S_n = P(n)$ with $P(n) = 3n^2 + 9n$. Induction on $n$. For $n = 0$: $S_0 = 0$ (empty sum) and $P(0) = 0$. Step: assume $2S_n = P(n)$. Then $2S_{n+1} = 2S_n + 2(3n + 6) = P(n) + 2(3n + 6)$. Expanding, $P(n+1) - P(n) = 6n + 12$, which is exactly $2(3n + 6)$. Hence $2S_{n+1} = P(n+1)$, completing the induction.
-/
