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

A row of Pascal's triangle adds up to $2^n$. With alternating signs it adds up to $0$, provided
$n \ge 1$:
$$\binom{n}{0} - \binom{n}{1} + \binom{n}{2} - \cdots \pm \binom{n}{n} = 0.$$
Combinatorially: an $n$-element set with $n \ge 1$ has as many subsets of even size as subsets
of odd size. (Toggle a fixed element in or out: that is an involution which changes the parity of
the size.)

Mathlib's version covers all $n$ at once:

    Int.alternating_sum_range_choose :
      ∑ m ∈ range (n + 1), (-1) ^ m * ↑(n.choose m) = if n = 0 then 1 else 0

This level is about row $n + 1$, which is never row $0$.
-/

/-- For $n \ge 0$, $\sum_{m=0}^{n+1} (-1)^m \binom{n+1}{m} = 0$. -/
theorem alternating_sums_row (n : ℕ) :
    ∑ m ∈ Finset.range (n + 2), (-1 : ℤ) ^ m * ((n + 1).choose m) = 0 := by
  hint "This is Mathlib's alternating row sum, for the row `n + 1`."
  hint (hidden := true) "Rewrite with `Int.alternating_sum_range_choose`. (Lean matches `n + 2`
  with `(n + 1) + 1`.)"
  hint (hidden := true) "Try `rw [Int.alternating_sum_range_choose]`."
  rw [Int.alternating_sum_range_choose]
  hint "The goal is `(if n + 1 = 0 then 1 else 0) = 0`. Is the condition true?"
  hint (hidden := true) "The condition is false; `norm_num` can see that and simplify."
  norm_num

/-!
# Conclusion

`norm_num` evaluated the condition `n + 1 = 0` to `False` and then simplified the `if`.
-/
