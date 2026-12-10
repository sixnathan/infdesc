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
id: alternating-sums.plus-minus
title: Plus, minus, plus, minus
---

# Intro

The simplest alternating sum is $1 - 1 + 1 - 1 + \cdots$. With an even number of terms it is
$0$, because the terms cancel in pairs.

We write the sign of the $i$-th term as $(-1)^i$.
-/

/-- $\sum_{i=0}^{2n-1} (-1)^i = 0$. -/
theorem alternating_sums_plus_minus (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i = 0 := by
  hint "Each step from `n` to `n + 1` adds two terms, and they cancel."
  hint (hidden := true) "Induct on `n`: `induction n with`, then cases `| zero => ...` and
  `| succ n ih => ...`."
  induction n with
  | zero =>
    hint "With `n = 0` the sum is empty."
    hint (hidden := true) "Lean can see this by computation: `rfl`."
    rfl
  | succ n ih =>
    hint "To use `{ih}`, write the sum as the sum over `range (2 * n)` plus the two new terms."
    hint (hidden := true) "Rewrite `2 * (n + 1)` as `2 * n + 1 + 1` with a `show … by ring` fact,
    then peel off two terms with `Finset.sum_range_succ` (twice) and use `{ih}`."
    hint (hidden := true) "Try `rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ, {ih}]`."
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    hint "The two new terms are $(-1)^{2n}$ and $(-1)^{2n+1}$. Relate the second to the first."
    hint (hidden := true) "`pow_succ : a ^ (n + 1) = a ^ n * a`. Rewrite with it; then `ring` sees
    the cancellation."
    hint (hidden := true) "Try `rw [pow_succ]`, then `ring`."
    rw [pow_succ]
    ring

/-!
# Conclusion

The last two terms of each block, $(-1)^{2n}$ and $(-1)^{2n}\cdot(-1)$, are a $\pm$ pair. This is
a baby version of the involution principle: the involution swaps $2k$ and $2k+1$.
-/
