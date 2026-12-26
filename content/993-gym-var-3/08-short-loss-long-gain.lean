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
id: gym-var-3.short-loss-long-gain
title: Short-term loss, long-term gain
difficulty: 3
tags: double-counting
family: Counting in two ways
needs: counting
---
-/

/-- There are no integers $a_0, a_1, \ldots, a_{11}$ such that any five consecutive ones have a negative sum while any eight consecutive ones have a positive sum. -/
theorem var3_short_loss_long_gain :
    ¬ ∃ a : ℕ → ℤ, (∀ i, i + 5 ≤ 12 → ∑ k ∈ Finset.range 5, a (i + k) < 0) ∧
      (∀ i, i + 8 ≤ 12 → 0 < ∑ k ∈ Finset.range 8, a (i + k)) := by
  hint (hidden := true) "Library facts you may need: `Finset.sum_comm : ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y` and `Finset.sum_lt_sum_of_nonempty : s.Nonempty → (∀ i ∈ s, f i < g i) → ∑ i ∈ s, f i < ∑ i ∈ s, g i`."
  hint (hidden := true) "There are eight blocks of five and five blocks of eight. Can you arrange the twelve numbers, with repetitions, so that you see all of them at once?"
  hint (hidden := true) "Write the $8 \\times 5$ table with entry $a_{i+k}$ in row $i$, column $k$. What are its rows? What are its columns?"
  hint (hidden := true) "Each row sum is negative and each column sum is positive, and the two totals are equal. Compare each total with a sum of zeros."
  hint (hidden := true) "Try `rintro ⟨a, h5, h8⟩`."
  rintro ⟨a, h5, h8⟩
  hint (hidden := true) "Try `have h1 : ∑ i ∈ Finset.range 8, ∑ k ∈ Finset.range 5, a (i + k) < ∑ i ∈ Finset.range 8, 0`, with `apply Finset.sum_lt_sum_of_nonempty`."
  have h1 : ∑ i ∈ Finset.range 8, ∑ k ∈ Finset.range 5, a (i + k) < ∑ i ∈ Finset.range 8, 0 := by
    apply Finset.sum_lt_sum_of_nonempty (by simp)
    intro i hi
    rw [Finset.mem_range] at hi
    exact h5 i (by omega)
  have h2 : ∑ k ∈ Finset.range 5, 0 < ∑ k ∈ Finset.range 5, ∑ i ∈ Finset.range 8, a (k + i) := by
    apply Finset.sum_lt_sum_of_nonempty (by simp)
    intro k hk
    rw [Finset.mem_range] at hk
    exact h8 k (by omega)
  rw [Finset.sum_comm] at h1
  simp only [add_comm] at h1 h2
  simp only [Finset.sum_const_zero] at h1 h2
  linarith

/-!
# Conclusion
Again a table counted by rows and by columns, now with numbers instead of marks. The difference: nobody gave you the table, and each $a_i$ appears in it several times.

# On paper
Suppose such integers exist. Form the table with $8$ rows ($0 \le i \le 7$) and $5$ columns ($0 \le k \le 4$) whose entry in row $i$ and column $k$ is $a_{i+k}$. The index $i + k$ runs from $0$ to $11$, so every entry is defined.

Row $i$ contains $a_i, a_{i+1}, \ldots, a_{i+4}$: five consecutive numbers, with a negative sum. Adding the eight rows, the sum of all entries is negative.

Column $k$ contains $a_k, a_{k+1}, \ldots, a_{k+7}$: eight consecutive numbers, with a positive sum. Adding the five columns, the sum of all entries is positive.

The sum of all entries cannot be both negative and positive, so no such integers exist.
-/
