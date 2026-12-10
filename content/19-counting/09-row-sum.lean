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
id: counting.row-sum
title: Summing a row
new_theorems: Nat.sum_range_choose Finset.mul_sum
disabled_tactics: simp norm_num decide
---

# Intro

Every subset of an $n$-element set has *some* size $k$ between $0$ and $n$. Sorting the subsets
by size and using the sum principle:
$$\sum_{k=0}^{n} \binom{n}{k} = 2^n.$$
So a row of Pascal's triangle adds up to a power of two. In Lean:

    Nat.sum_range_choose : ∑ m ∈ Finset.range (n + 1), n.choose m = 2 ^ n

The sum is over `Finset.range (n + 1)`, that is, $m = 0, 1, \ldots, n$. Type `∑` as `\sum`.

To move a constant factor across a sum, use

    Finset.mul_sum : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i

The arrow in `rw [← Finset.mul_sum]` uses it from right to left, pulling the factor out.
-/

/-- $\sum_{m=0}^{n} 3\binom{n}{m} = 3 \cdot 2^n$. -/
theorem counting_row_sum (n : ℕ) : ∑ m ∈ Finset.range (n + 1), 3 * n.choose m = 3 * 2 ^ n := by
  hint "This is not quite a row of Pascal's triangle yet: every term carries a factor 3."
  hint (hidden := true) "Pull the 3 out of the sum with `Finset.mul_sum`, used from right to left."
  hint (hidden := true) "Try `rw [← Finset.mul_sum]`."
  rw [← Finset.mul_sum]
  hint "Now the sum is exactly a row of Pascal's triangle."
  hint (hidden := true) "Try `rw [Nat.sum_range_choose]`."
  rw [Nat.sum_range_choose]

/-!
# Conclusion

The arrow `←` makes `rw` use an equation from right to left. Here we spotted the right-hand side
of `Finset.mul_sum` in the goal and folded it back into the left-hand side.
-/
