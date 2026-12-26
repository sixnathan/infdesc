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
id: countable.union
title: Unions
new_definitions: Set.Finite
new_theorems: Set.Finite.countable Set.Countable.union
goal_form: intro hs ht
---

# Intro

Finite sets are countable, and a union of two countable sets is countable: list them alternately.

```
Set.Finite.countable : s.Finite → s.Countable
Set.Countable.union : s.Countable → t.Countable → (s ∪ t).Countable
```
-/

/-- The union of a finite set and a countable set is countable. -/
theorem countable_union {α : Type} (s t : Set α) :
    s.Finite → t.Countable → (s ∪ t).Countable := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hs ht`."
  intro hs ht
  hint "The union rule needs both sets countable. What about `s`?"
  hint (hidden := true) "Turn `hs : s.Finite` into `s.Countable` with `Set.Finite.countable`."
  hint (hidden := true) "Try `have hs' := Set.Finite.countable hs`."
  have hs' := Set.Finite.countable hs
  hint "Now both sets are countable."
  hint (hidden := true) "Try `exact Set.Countable.union hs' ht`."
  exact Set.Countable.union hs' ht

/-!
# Conclusion

In one go: `hs.countable.union ht`.

# On paper
Every finite set is countable, so $s$ is countable. The union of two countable sets is countable: if both are nonempty, list $s$ as $a_0, a_1, \ldots$ and $t$ as $b_0, b_1, \ldots$, and then $a_0, b_0, a_1, b_1, \ldots$ lists $s \cup t$ (if one is empty, the union is the other). Hence $s \cup t$ is countable.
-/
