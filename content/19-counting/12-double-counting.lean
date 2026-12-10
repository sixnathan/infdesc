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

**Double counting** means computing one quantity in two different ways and setting the answers
equal. Here we use it to find $0 + 1 + \cdots + n$.

New lemmas about sums:

* `Finset.sum_range_reflect f n : ∑ j ∈ range n, f (n - 1 - j) = ∑ j ∈ range n, f j`
  (reading a sum backwards);
* `Finset.sum_add_distrib : ∑ (f i + g i) = ∑ f i + ∑ g i`;
* `Finset.sum_congr rfl : (∀ x ∈ s, f x = g x) → s.sum f = s.sum g` (change the summand
  termwise);
* `Finset.sum_const : ∑ _x ∈ s, b = s.card • b` together with `smul_eq_mul`;
* `Finset.mem_range : m ∈ range n ↔ m < n`.
-/

/-- $2 \sum_{i=0}^{n} i = n(n+1)$. -/
theorem counting_double_counting (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  hint "Write the sum forwards and backwards, and add the two term by term. What does each column
  add up to?"
  hint (hidden := true) "Each column adds up to `n`, and there are `n + 1` columns. Start by
  recording the backwards sum with `Finset.sum_range_reflect`."
  hint (hidden := true) "Try `have h := Finset.sum_range_reflect (fun i => i) (n + 1)`."
  have h := Finset.sum_range_reflect (fun i => i) (n + 1)
  hint "Now a `calc` chain: twice the sum, then forwards plus backwards, then one sum of columns,
  then a constant sum, then `n * (n + 1)`."
  hint (hidden := true) "The skeleton, with each `by` still to fill in:
```
calc 2 * ∑ i ∈ Finset.range (n + 1), i
    = ∑ i ∈ Finset.range (n + 1), i + ∑ i ∈ Finset.range (n + 1), (n + 1 - 1 - i) := by ...
  _ = ∑ i ∈ Finset.range (n + 1), (i + (n + 1 - 1 - i)) := by ...
  _ = ∑ i ∈ Finset.range (n + 1), n := by ...
  _ = n * (n + 1) := by ...
```"
  hint (hidden := true) "In the first step, `rw [{h}]` turns the backwards sum into the forwards
  one, and `ring` finishes."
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
        hint (hidden := true) "Try `apply Finset.sum_congr rfl`, then introduce `i` and its
        membership."
        apply Finset.sum_congr rfl
        intro i hi
        hint "You know `{i} ∈ Finset.range (n + 1)`, an inequality in disguise."
        hint (hidden := true) "Turn it into `{i} < n + 1` with `rw [Finset.mem_range] at {hi}`;
        then `omega` handles the truncated subtraction."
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

Each column of the doubled sum was $i + (n - i) = n$. That is the double-counting idea: the
total of the grid computed by columns equals the total computed by rows.
-/
