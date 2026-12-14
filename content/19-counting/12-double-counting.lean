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
id: counting.double-counting
title: Double counting
new_theorems: Finset.sum_range_reflect Finset.sum_add_distrib Finset.sum_congr Finset.sum_const Finset.mem_range smul_eq_mul
disabled_tactics: simp decide
blocked_theorems: Finset.sum_range_id_mul_two Finset.sum_range_id
---

# Intro

**Double counting.** Compute one quantity in two ways and set the answers equal. Here it finds
$0 + 1 + \cdots + n$, with these lemmas about sums:

```
Finset.sum_range_reflect f n : ∑ j ∈ range n, f (n - 1 - j) = ∑ j ∈ range n, f j
Finset.sum_add_distrib : ∑ (f i + g i) = ∑ f i + ∑ g i
Finset.sum_congr rfl : (∀ x ∈ s, f x = g x) → s.sum f = s.sum g
Finset.sum_const : ∑ _x ∈ s, b = s.card • b     -- then smul_eq_mul
Finset.mem_range : m ∈ range n ↔ m < n
```
-/

/-- $2 \sum_{i=0}^{n} i = n(n+1)$. -/
theorem counting_double_counting (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  hint "Add the sum to itself written backwards. What does each column give?"
  hint (hidden := true) "Each column gives `n`. Record the backwards sum with
  `Finset.sum_range_reflect`."
  hint (hidden := true) "Try `have h := Finset.sum_range_reflect (fun i => i) (n + 1)`."
  have h := Finset.sum_range_reflect (fun i => i) (n + 1)
  hint "A `calc` chain: double, forwards plus backwards, columns, constant sum."
  hint (hidden := true) "The skeleton, each `by` still to fill in:
```
calc 2 * ∑ i ∈ Finset.range (n + 1), i
    = ∑ i ∈ Finset.range (n + 1), i + ∑ i ∈ Finset.range (n + 1), (n + 1 - 1 - i) := by ...
  _ = ∑ i ∈ Finset.range (n + 1), (i + (n + 1 - 1 - i)) := by ...
  _ = ∑ i ∈ Finset.range (n + 1), n := by ...
  _ = n * (n + 1) := by ...
```"
  hint (hidden := true) "First step: try `rw [{h}]`, then `ring`."
  calc 2 * ∑ i ∈ Finset.range (n + 1), i
      = ∑ i ∈ Finset.range (n + 1), i + ∑ i ∈ Finset.range (n + 1), (n + 1 - 1 - i) := by
        rw [h]
        ring
    _ = ∑ i ∈ Finset.range (n + 1), (i + (n + 1 - 1 - i)) := by
        hint "Two sums over the same range combine into one."
        hint (hidden := true) "Try `rw [Finset.sum_add_distrib]`."
        rw [Finset.sum_add_distrib]
    _ = ∑ i ∈ Finset.range (n + 1), n := by
        hint "Show the summands agree term by term."
        hint (hidden := true) "Try `apply Finset.sum_congr rfl`, then `intro i hi`."
        apply Finset.sum_congr rfl
        intro i hi
        hint "`{i} ∈ Finset.range (n + 1)` is an inequality in disguise."
        hint (hidden := true) "Make it `{i} < n + 1`: try `rw [Finset.mem_range] at {hi}`, then
        `omega`."
        rw [Finset.mem_range] at hi
        omega
    _ = n * (n + 1) := by
        hint "A constant sum: `n + 1` copies of `n`."
        hint (hidden := true) "Try `rw [Finset.sum_const, Finset.card_range, smul_eq_mul]`, then
        `ring`."
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-!
# Conclusion

Each column was $i + (n - i) = n$. A grid totalled by columns and by rows gives the same number:
that is double counting.

# On paper
Let $S = \sum_{i=0}^{n} i$. As $i$ runs over $0, \ldots, n$ so does $n - i$, so also $S = \sum_{i=0}^{n} (n - i)$. Adding the two expressions term by term, $2S = \sum_{i=0}^{n} (i + (n - i)) = \sum_{i=0}^{n} n$. This is $n + 1$ copies of $n$, so $2S = n(n+1)$.
-/
