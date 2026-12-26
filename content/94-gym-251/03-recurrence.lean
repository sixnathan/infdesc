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
id: gym-251.recurrence
title: Solving a recurrence
difficulty: 1
tags: recurrences induction
needs: induction
---
-/

/-- `T 0 = 0`, `T (n + 1) = 3 * T n + 2`. -/
def T : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * T n + 2

/-- Let $T(0) = 0$ and $T(n+1) = 3T(n) + 2$. Then $T(n) + 1 = 3^n$ for every $n$. -/
theorem gym_251_recurrence (n : ℕ) : T n + 1 = 3 ^ n := by
  hint (hidden := true) "Induct on `n`; in the step unfold `T (k + 1)` and `3 ^ (k + 1)`."
  hint (hidden := true) "Try `induction n with`, then `| zero => rfl` and `| succ k ih => ...`."
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [T, pow_succ]
    omega

/-!
# On paper
Induct on $n$. For $n = 0$: $T(0) + 1 = 1 = 3^0$. For the step, assume $T(k) + 1 = 3^k$. Then $T(k+1) + 1 = 3T(k) + 3 = 3(T(k) + 1) = 3 \cdot 3^k = 3^{k+1}$.
-/
