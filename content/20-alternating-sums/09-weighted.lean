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
id: alternating-sums.weighted
title: An alternating sum of integers
new_theorems: pow_mul neg_one_sq
---

# Intro

Now a sum where the terms do not all have the same size:
$$0 - 1 + 2 - 3 + \cdots + (2n-2) - (2n-1) = -n.$$

Two new lemmas about powers:

* `pow_mul : a ^ (m * n) = (a ^ m) ^ n`;
* `neg_one_sq : (-1) ^ 2 = 1`.
-/

/-- $\sum_{i=0}^{2n-1} (-1)^i\, i = -n$. -/
theorem alternating_sums_weighted (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * i = -n := by
  hint "Group the terms in pairs: each pair $(2k) - (2k+1)$ contributes $-1$."
  hint (hidden := true) "So induct on `n`, as two levels ago. The base case is `rfl`."
  hint (hidden := true) "Try `induction n with`, then `| zero => rfl` and `| succ n ih => ...`."
  induction n with
  | zero => rfl
  | succ n ih =>
    hint "As before: write the sum as the sum over `range (2 * n)` plus two new terms."
    hint (hidden := true) "Rewrite `2 * (n + 1)` as `2 * n + 1 + 1`, peel off two terms with
    `Finset.sum_range_succ`, use `{ih}`."
    hint (hidden := true) "Try `rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ, {ih}]`."
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    hint "The sign $(-1)^{2n}$ is really $1$."
    hint (hidden := true) "`pow_succ`, `pow_mul` and `neg_one_sq` turn the signs into `1 ^ n`
    and `1 ^ n * -1`."
    hint (hidden := true) "Try `rw [pow_succ, pow_mul, neg_one_sq]`."
    rw [pow_succ, pow_mul, neg_one_sq]
    hint "What is left is bookkeeping: `1 ^ n` and casts such as `↑(2 * n + 1)`."
    hint (hidden := true) "Let `norm_num` clean up `1 ^ n` and the casts, then `ring`."
    norm_num
    ring

/-!
# Conclusion

Notice how much of the work was bookkeeping with signs and casts. That is typical: the idea was
"pair up the terms", and the rest is checking that the pairs behave.
-/
