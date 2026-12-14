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

Now the terms grow:
$$0 - 1 + 2 - 3 + \cdots + (2n-2) - (2n-1) = -n.$$
Two lemmas about powers help with the signs:

```
pow_mul : a ^ (m * n) = (a ^ m) ^ n
neg_one_sq : (-1) ^ 2 = 1
```
-/

/-- $\sum_{i=0}^{2n-1} (-1)^i\, i = -n$. -/
theorem alternating_sums_weighted (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i * i = -n := by
  hint "Pair the terms: each pair $(2k) - (2k+1)$ contributes $-1$."
  hint (hidden := true) "Induct on `n`, as two levels ago. The base case is `rfl`."
  hint (hidden := true) "Try `induction n with`, then `| zero => rfl` and `| succ n ih => ...`."
  induction n with
  | zero => rfl
  | succ n ih =>
    hint "As before: the sum over `range (2 * n)` plus two new terms."
    hint (hidden := true) "Rewrite `2 * (n + 1)`, peel two terms, use `{ih}`."
    hint (hidden := true) "Try `rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ, {ih}]`."
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    hint "The sign $(-1)^{2n}$ is really $1$."
    hint (hidden := true) "`pow_succ`, `pow_mul` and `neg_one_sq` turn the signs into `1 ^ n`."
    hint (hidden := true) "Try `rw [pow_succ, pow_mul, neg_one_sq]`."
    rw [pow_succ, pow_mul, neg_one_sq]
    hint "What is left: `1 ^ n` and casts such as `↑(2 * n + 1)`."
    hint (hidden := true) "Try `norm_num`, then `ring`."
    norm_num
    ring

/-!
# Conclusion

The idea was to pair up the terms. Most of the work was checking that signs and casts behave,
which is typical.

# On paper
By induction on $n$. For $n = 0$ the sum is empty and equals $0 = -0$. Suppose the terms with $i < 2n$ sum to $-n$. The next two terms are $(-1)^{2n} \cdot 2n = 2n$ and $(-1)^{2n+1}(2n+1) = -(2n+1)$, because $(-1)^{2n} = ((-1)^2)^n = 1$. So the terms with $i < 2n + 2$ sum to $-n + 2n - (2n + 1) = -(n + 1)$.
-/
