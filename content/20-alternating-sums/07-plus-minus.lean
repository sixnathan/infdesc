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

We write the sign of the $i$-th term as $(-1)^i$. For the inductive step, `2 * (n + 1)` should
be seen as `2 * n + 1 + 1` so that `Finset.sum_range_succ` can peel off two terms. A useful
trick is

    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]

The lemma `pow_succ : a ^ (n + 1) = a ^ n * a` relates consecutive signs.
-/

/-- $\sum_{i=0}^{2n-1} (-1)^i = 0$. -/
theorem alternating_sums_plus_minus (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i = 0 := by
  hint "Induct on `n`."
  induction n with
  | zero =>
    hint "With `n = 0` the sum is empty. Lean can see this by computation: `rfl`."
    rfl
  | succ n ih =>
    hint "Rewrite `2 * (n + 1)` as `2 * n + 1 + 1`, then peel off two terms with
    `Finset.sum_range_succ` (twice) and use `{ih}`."
    hint (hidden := true) "Try `rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ, {ih}]`."
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    hint "The two new terms are $(-1)^{2n}$ and $(-1)^{2n+1}$. Rewrite the second with `pow_succ`;
    then `ring` sees the cancellation."
    rw [pow_succ]
    ring

/-!
# Conclusion

The last two terms of each block, $(-1)^{2n}$ and $(-1)^{2n}\cdot(-1)$, are a $\pm$ pair. This is
a baby version of the involution principle: the involution swaps $2k$ and $2k+1$.
-/
