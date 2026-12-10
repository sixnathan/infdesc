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
id: finite-sets.boss
title: "Boss: no room for both"
new_theorems: Finset.union_subset Finset.card_range
---

# Intro

Two sets `s` and `t`, each with `6` elements, are both drawn from the ten numbers
`{0, 1, …, 9}` (that is, `Finset.range 10`). Show that they must share an element.

Two new facts are in your inventory. A union of subsets of `u` is a subset of `u`:

    Finset.union_subset : s ⊆ u → t ⊆ u → s ∪ t ⊆ u

and `Finset.card_range n : (Finset.range n).card = n`.
-/

/-- Two $6$-element subsets of $\{0, 1, \ldots, 9\}$ cannot be disjoint. -/
theorem finite_sets_boss (s t : Finset ℕ) (hs : s ⊆ Finset.range 10) (ht : t ⊆ Finset.range 10)
    (hs6 : s.card = 6) (ht6 : t.card = 6) : ¬ Disjoint s t := by
  hint "The goal is a negation. What can you assume?"
  hint (hidden := true) "Suppose they are disjoint, and look for a contradiction."
  hint (hidden := true) "Try `intro hd`."
  intro hd
  hint "If `s` and `t` were disjoint, how big would `s ∪ t` be?"
  hint (hidden := true) "Count the union with the addition principle,
    `Finset.card_union_of_disjoint`."
  hint (hidden := true) "Try `have h1 := Finset.card_union_of_disjoint hd`."
  have h1 := Finset.card_union_of_disjoint hd
  hint "Now bound `s ∪ t` from above."
  hint (hidden := true) "It sits inside `Finset.range 10`: combine `Finset.union_subset` with
    `Finset.card_le_card`."
  hint (hidden := true) "Try `have h2 := Finset.card_le_card (Finset.union_subset hs ht)`."
  have h2 := Finset.card_le_card (Finset.union_subset hs ht)
  hint "Turn `(Finset.range 10).card` into a number; then the numbers contradict each other."
  hint (hidden := true) "Rewrite `h2` with `Finset.card_range`, then `omega`."
  hint (hidden := true) "Try `rw [Finset.card_range] at h2`, then `omega`."
  rw [Finset.card_range] at h2
  omega

/-!
# Conclusion

This is pigeonhole reasoning on sets: `12` elements' worth of "room" are needed, only `10` are
available. You now know how to measure finite sets, compare them with functions, and count unions
and products. Next: what happens when sets are infinite?
-/
