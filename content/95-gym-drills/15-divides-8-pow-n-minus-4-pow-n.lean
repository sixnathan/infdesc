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
id: gym-drills.divides-8-pow-n-minus-4-pow-n
title: 4 divides 8^n - 4^n
difficulty: 2
tags: divisibility induction number-theory
needs: induction
---
-/

/-- For every natural number $n$, $4 \mid 8^n - 4^n$ (in $\mathbb{Z}$). -/
theorem drill_divides_8_pow_n_minus_4_pow_n (n : ℕ) : (4 : ℤ) ∣ 8 ^ n - 4 ^ n := by
  hint (hidden := true) "Induct on $n$. In the step, write $8^{k+1} - 4^{k+1} = 8(8^k - 4^k) + 4 \\cdot 4^k$."
  hint (hidden := true) "From `ih` get `c` with $8^k - 4^k = 4 c$; the new witness is $8 c + 4^k$."
  hint (hidden := true) "Try `induction n with | zero => norm_num | succ k ih => ...`."
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    use 8 * c + 4 ^ k
    rw [pow_succ, pow_succ]
    linarith

/-!
# On paper
Induction on $n$. For $n = 0$: $8^0 - 4^0 = 0 = 4 \cdot 0$. Suppose $8^k - 4^k = 4 c$ for an integer $c$. Then $8^{k+1} - 4^{k+1} = 8(8^k - 4^k) + (8 - 4)4^k = 4(8 c + 4^k)$, so $4$ divides it. This completes the induction.
-/
