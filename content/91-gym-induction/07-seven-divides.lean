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
id: gym-induction.seven-divides
title: Divisible by seven
difficulty: 2
tags: induction divisibility
needs: induction
---
-/

/-- For every $n$, $7 \mid 3^{2n+1} + 2^{n+2}$. -/
theorem gym_induction_seven_divides (n : ℕ) : 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  hint (hidden := true) "Induct on $n$. Write the expression for $k+1$ as $2$ times the expression for $k$ plus $7 \\cdot 3^{2k+1}$."
  hint (hidden := true) "Try `induction n with | zero => norm_num | succ k ih => ...`."
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    use 2 * a + 3 ^ (2 * k + 1)
    have h : 3 ^ (2 * (k + 1) + 1) + 2 ^ (k + 1 + 2)
        = 2 * (3 ^ (2 * k + 1) + 2 ^ (k + 2)) + 7 * 3 ^ (2 * k + 1) := by ring
    rw [h, ha]
    ring

/-!
# On paper
By induction on $n$. For $n = 0$: $3 + 4 = 7$. Suppose $3^{2k+1} + 2^{k+2} = 7a$. Then
$$3^{2k+3} + 2^{k+3} = 9 \cdot 3^{2k+1} + 2 \cdot 2^{k+2} = 2\left(3^{2k+1} + 2^{k+2}\right) + 7 \cdot 3^{2k+1} = 7\left(2a + 3^{2k+1}\right).$$
The trick is to split $9 = 2 + 7$, matching the factor $2$ of the other term.
-/
