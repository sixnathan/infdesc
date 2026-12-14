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
id: alternating-sums.row
title: The alternating row sum
new_theorems: Int.alternating_sum_range_choose
---

# Intro

**The alternating row sum.** With alternating signs, a row of Pascal's triangle adds up to $0$
when $n \ge 1$:
$$\binom{n}{0} - \binom{n}{1} + \binom{n}{2} - \cdots \pm \binom{n}{n} = 0.$$
Toggling a fixed element pairs the subsets of even size with those of odd size. Mathlib covers
every $n$:

```
Int.alternating_sum_range_choose :
  ∑ m ∈ range (n + 1), (-1) ^ m * ↑(n.choose m) = if n = 0 then 1 else 0
```
-/

/-- For $n \ge 0$, $\sum_{m=0}^{n+1} (-1)^m \binom{n+1}{m} = 0$. -/
theorem alternating_sums_row (n : ℕ) :
    ∑ m ∈ Finset.range (n + 2), (-1 : ℤ) ^ m * ((n + 1).choose m) = 0 := by
  hint "This is Mathlib's alternating row sum, for row `n + 1`."
  hint (hidden := true) "Use `Int.alternating_sum_range_choose`; `n + 2` matches `(n + 1) + 1`."
  hint (hidden := true) "Try `rw [Int.alternating_sum_range_choose]`."
  rw [Int.alternating_sum_range_choose]
  hint "Is the condition `n + 1 = 0` true?"
  hint (hidden := true) "It is false, and `norm_num` sees that. Try `norm_num`."
  norm_num

/-!
# On paper
Let $N = n + 1$, so $N \ge 1$. By the binomial theorem,
$$\sum_{m=0}^{N} (-1)^m \binom{N}{m} = (1 + (-1))^N = 0^N = 0,$$
since $N \ne 0$. Equivalently, toggling a fixed element pairs the even-size subsets of an $N$-element set with the odd-size ones.
-/
