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
id: finite-sets.disjoint-union
title: The addition principle
new_definitions: Disjoint
new_theorems: Finset.card_union_of_disjoint
goal_form: intro h hs ht
---

# Intro

**Definition.** Sets are *disjoint* when they have no element in common, written `Disjoint s t`.
Then nothing is counted twice, and sizes add:

```
Finset.card_union_of_disjoint : Disjoint s t → (s ∪ t).card = s.card + t.card
```

This is the *addition principle*.
-/

/-- If $s$ and $t$ are disjoint with $|s| = 3$ and $|t| = 4$, then $|s \cup t| = 7$. -/
theorem finite_sets_disjoint_union (s t : Finset ℕ) :
    Disjoint s t → s.card = 3 → t.card = 4 → (s ∪ t).card = 7 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h hs ht`."
  intro h hs ht
  hint "What does disjointness say about the size of the union?"
  hint (hidden := true) "Rewrite with `Finset.card_union_of_disjoint h`."
  hint (hidden := true) "Try `rw [Finset.card_union_of_disjoint h]`."
  rw [Finset.card_union_of_disjoint h]
  hint "Substitute the sizes you know."
  hint (hidden := true) "Try `rw [hs, ht]`."
  rw [hs, ht]

/-!
# On paper
Since $s$ and $t$ are disjoint, no element is counted twice, and the addition principle gives $|s \cup t| = |s| + |t| = 3 + 4 = 7$.
-/
