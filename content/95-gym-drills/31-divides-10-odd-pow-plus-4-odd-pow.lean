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
id: gym-drills.divides-10-odd-pow-plus-4-odd-pow
title: 14 divides 10^(2n+1) + 4^(2n+1)
difficulty: 2
tags: divisibility induction number-theory
needs: induction
---
-/

/-- For every natural number $n$, $14 \mid 10^{2n+1} + 4^{2n+1}$. -/
theorem drill_divides_10_odd_pow_plus_4_odd_pow (n : ℕ) : (14 : ℤ) ∣ 10 ^ (2 * n + 1) + 4 ^ (2 * n + 1) := by
  hint (hidden := true) "Induct on $n$. Multiply the sum for $k$ by $100$ and correct the error term $4^{2k+1}(100 - 16)$; note $100 - 16 = 6 \\cdot 14$."
  hint (hidden := true) "In the step, rewrite $10^{2(k+1)+1}$ as $10^{2k+1} \\cdot 100$ (a `have` proved by `ring`), likewise for $4$, and use the witness $100 c - 6 \\cdot 4^{2k+1}$."
  hint (hidden := true) "Try `induction n with | zero => norm_num | succ k ih => ...`."
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    use 100 * c - 6 * 4 ^ (2 * k + 1)
    have ea : (10 : ℤ) ^ (2 * (k + 1) + 1) = 10 ^ (2 * k + 1) * 100 := by ring
    have eb : (4 : ℤ) ^ (2 * (k + 1) + 1) = 4 ^ (2 * k + 1) * 16 := by ring
    rw [ea, eb]
    linarith

/-!
# On paper
Induction on $n$. For $n = 0$ the number is $10 + 4 = 14$. Suppose $10^{2k+1} + 4^{2k+1} = 14 c$ with $c \in \mathbb{Z}$. Then $10^{2k+3} + 4^{2k+3} = 100(10^{2k+1} + 4^{2k+1}) - 4^{2k+1}(100 - 16)$. The first term is $100 \cdot 14 c$ and $100 - 16 = 6 \cdot 14$, so the whole equals $14(100 c - 6 \cdot 4^{2k+1})$, a multiple of $14$. This completes the induction.
-/
