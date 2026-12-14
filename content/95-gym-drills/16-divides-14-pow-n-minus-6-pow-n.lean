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
id: gym-drills.divides-14-pow-n-minus-6-pow-n
title: 8 divides 14^n - 6^n
difficulty: 2
tags: number-theory induction divisibility
---
-/

/-- For every natural number $n$, $8 \mid 14^n - 6^n$ (in $\mathbb{Z}$). -/
theorem drill_divides_14_pow_n_minus_6_pow_n (n : ℕ) : (8 : ℤ) ∣ 14 ^ n - 6 ^ n := by
  hint (hidden := true) "Induct on $n$. In the step, write $14^{k+1} - 6^{k+1} = 14(14^k - 6^k) + 8 \\cdot 6^k$."
  hint (hidden := true) "From `ih` get `c` with $14^k - 6^k = 8 c$; the new witness is $14 c + 6^k$."
  hint (hidden := true) "Try `induction n with | zero => norm_num | succ k ih => ...`."
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    use 14 * c + 6 ^ k
    rw [pow_succ, pow_succ]
    linarith

/-!
# On paper
Induction on $n$. For $n = 0$: $14^0 - 6^0 = 0 = 8 \cdot 0$. Suppose $14^k - 6^k = 8 c$ for an integer $c$. Then $14^{k+1} - 6^{k+1} = 14(14^k - 6^k) + (14 - 6)6^k = 8(14 c + 6^k)$, so $8$ divides it. This completes the induction.
-/
