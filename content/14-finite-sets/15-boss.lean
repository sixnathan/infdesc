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
title: "No room for both"
new_theorems: Finset.union_subset Finset.card_range
goal_form: intro hs ht hs6 ht6
---

# Intro

`Finset.range 10` is `{0, 1, …, 9}`. Two new facts are in your inventory:

```
Finset.union_subset : s ⊆ u → t ⊆ u → s ∪ t ⊆ u
Finset.card_range n : (Finset.range n).card = n
```
-/

/-- Two $6$-element subsets of $\{0, 1, \ldots, 9\}$ cannot be disjoint. -/
theorem finite_sets_no_room_for_both (s t : Finset ℕ) :
    s ⊆ Finset.range 10 → t ⊆ Finset.range 10 → s.card = 6 → t.card = 6 → ¬ Disjoint s t := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hs ht hs6 ht6`."
  intro hs ht hs6 ht6
  hint "The goal is a negation. What can you assume?"
  hint (hidden := true) "Suppose they are disjoint, and look for a contradiction."
  hint (hidden := true) "Try `intro hd`."
  intro hd
  hint "If `s` and `t` were disjoint, how big would `s ∪ t` be?"
  hint (hidden := true) "Use the addition principle, `Finset.card_union_of_disjoint`."
  hint (hidden := true) "Try `have h1 := Finset.card_union_of_disjoint hd`."
  have h1 := Finset.card_union_of_disjoint hd
  hint "Now bound `s ∪ t` from above."
  hint (hidden := true) "Combine `Finset.union_subset` with `Finset.card_le_card`."
  hint (hidden := true) "Try `have h2 := Finset.card_le_card (Finset.union_subset hs ht)`."
  have h2 := Finset.card_le_card (Finset.union_subset hs ht)
  hint "Make `(Finset.range 10).card` a number. Do the numbers clash?"
  hint (hidden := true) "Rewrite `h2` with `Finset.card_range`, then `omega`."
  hint (hidden := true) "Try `rw [Finset.card_range] at h2`, then `omega`."
  rw [Finset.card_range] at h2
  omega

/-!
# Conclusion

Pigeonhole on sets: the two sets need `12` elements' worth of room, and only `10` are available.

# On paper
Suppose for contradiction that $s$ and $t$ are disjoint. By the addition principle, $|s \cup t| = |s| + |t| = 6 + 6 = 12$. But $s$ and $t$ are both subsets of $\{0, 1, \ldots, 9\}$, so $s \cup t$ is too, and a subset is no bigger than the set containing it: $|s \cup t| \le 10$. This gives $12 \le 10$, a contradiction. Hence $s$ and $t$ are not disjoint.
-/
