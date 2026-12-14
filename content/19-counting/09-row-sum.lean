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

**Summing a row.** Sort the subsets of an $n$-element set by size:
$$\sum_{k=0}^{n} \binom{n}{k} = 2^n.$$
A row of Pascal's triangle adds up to a power of two. To move a constant factor across a sum,
use `Finset.mul_sum`; `rw [← Finset.mul_sum]` pulls it out.

```
Nat.sum_range_choose : ∑ m ∈ Finset.range (n + 1), n.choose m = 2 ^ n
Finset.mul_sum : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i
```

Type `\sum` for ∑.
-/

/-- $\sum_{m=0}^{n} 3\binom{n}{m} = 3 \cdot 2^n$. -/
theorem counting_row_sum (n : ℕ) : ∑ m ∈ Finset.range (n + 1), 3 * n.choose m = 3 * 2 ^ n := by
  hint "Every term carries a factor 3: not a row yet."
  hint (hidden := true) "Pull the 3 out with `Finset.mul_sum`, right to left."
  hint (hidden := true) "Try `rw [← Finset.mul_sum]`."
  rw [← Finset.mul_sum]
  hint "Now the sum is a row of Pascal's triangle."
  hint (hidden := true) "Try `rw [Nat.sum_range_choose]`."
  rw [Nat.sum_range_choose]

/-!
# On paper
Every term has a factor $3$, so $\sum_{m=0}^{n} 3\binom{n}{m} = 3 \sum_{m=0}^{n} \binom{n}{m}$. The remaining sum counts all subsets of an $n$-element set, sorted by size, so it equals $2^n$. Hence the sum is $3 \cdot 2^n$.
-/
