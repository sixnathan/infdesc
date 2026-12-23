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
disabled_tactics: simp norm_num
---

# Intro

The simplest alternating sum, $1 - 1 + 1 - 1 + \cdots$, is $0$ when the number of terms is even:
the terms cancel in pairs. The sign of term $i$ is $(-1)^i$.
-/

/-- $\sum_{i=0}^{2n-1} (-1)^i = 0$. -/
theorem alternating_sums_plus_minus (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (-1 : ℤ) ^ i = 0 := by
  hint "Going from `n` to `n + 1` adds two terms, and they cancel."
  hint (hidden := true) "Try `induction n with`, then `| zero => ...` and `| succ n ih => ...`."
  induction n with
  | zero =>
    hint "With `n = 0` the sum is empty."
    hint (hidden := true) "Lean can compute it. Try `rfl`."
    rfl
  | succ n ih =>
    hint "To use `{ih}`, split off the two new terms."
    hint (hidden := true) "Rewrite `2 * (n + 1)`, peel twice with `Finset.sum_range_succ`, use `{ih}`."
    hint (hidden := true) "Try `rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ, {ih}]`."
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    hint "The new terms are $(-1)^{2n}$ and $(-1)^{2n+1}$. Relate the second to the first."
    hint (hidden := true) "`pow_succ : a ^ (n + 1) = a ^ n * a`. Then `ring` sees it."
    hint (hidden := true) "Try `rw [pow_succ]`, then `ring`."
    rw [pow_succ]
    ring

/-!
# Conclusion

Each new pair, $(-1)^{2n}$ and $(-1)^{2n} \cdot (-1)$, cancels: a small involution principle,
with the involution swapping $2k$ and $2k+1$.

# On paper
By induction on $n$. For $n = 0$ the sum is empty, so it is $0$. Suppose the first $2n$ terms sum to $0$. The first $2n + 2$ terms are those plus $(-1)^{2n}$ and $(-1)^{2n+1} = -(-1)^{2n}$, so their sum is $0 + (-1)^{2n} - (-1)^{2n} = 0$.
-/
