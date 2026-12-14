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
id: gym-induction.three-divides
title: Divisible by three
difficulty: 1
tags: induction divisibility
---
-/

/-- For every $n$, $3 \mid n^3 + 2n$. -/
theorem gym_induction_three_divides (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  hint (hidden := true) "Induct on $n$. Expand $(k+1)^3 + 2(k+1)$: it is $k^3 + 2k$ plus a multiple of $3$."
  hint (hidden := true) "Try `induction n with | zero => norm_num | succ k ih => ...`."
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    use a + k ^ 2 + k + 1
    have h : (k + 1) ^ 3 + 2 * (k + 1) = (k ^ 3 + 2 * k) + 3 * (k ^ 2 + k + 1) := by ring
    rw [h, ha]
    ring

/-!
# On paper
By induction on $n$. For $n = 0$, $3 \mid 0$. Suppose $k^3 + 2k = 3a$. Expanding,
$$(k+1)^3 + 2(k+1) = (k^3 + 2k) + 3(k^2 + k + 1) = 3(a + k^2 + k + 1),$$
so $3$ divides it as well.
-/
