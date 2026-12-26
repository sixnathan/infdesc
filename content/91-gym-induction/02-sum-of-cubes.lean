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
id: gym-induction.sum-of-cubes
title: Sum of cubes
difficulty: 1
tags: induction sums
needs: induction
---
-/

/-- `sumBelow f n` is `f 0 + f 1 + ⋯ + f (n - 1)`, defined by recursion on `n`. -/
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBelow f n + f n

lemma sumBelow_zero (f : ℕ → ℕ) : sumBelow f 0 = 0 := rfl

lemma sumBelow_succ (f : ℕ → ℕ) (n : ℕ) : sumBelow f (n + 1) = sumBelow f n + f n := rfl

/-- For every $n$, $4\sum_{i=0}^{n} i^3 = n^2(n+1)^2$. -/
theorem gym_induction_sum_of_cubes (n : ℕ) : 4 * sumBelow (fun i ↦ i ^ 3) (n + 1) = n ^ 2 * (n + 1) ^ 2 := by
  hint (hidden := true) "Induct on $n$. In the step, split off the last term, distribute the $4$ and use the hypothesis."
  hint (hidden := true) "Try `induction n with | zero => rfl | succ k ih => ...`."
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumBelow_succ, mul_add, ih]
    ring

/-!
# On paper
By induction on $n$. For $n = 0$ both sides are $0$. Suppose $4\sum_{i\le k} i^3 = k^2(k+1)^2$. Then
$$4\sum_{i\le k+1} i^3 = k^2(k+1)^2 + 4(k+1)^3 = (k+1)^2(k^2 + 4k + 4) = (k+1)^2(k+2)^2,$$
which is the claim for $k+1$. So the sum of the first cubes is the square of $\frac{n(n+1)}{2}$, the sum of the first numbers.
-/
