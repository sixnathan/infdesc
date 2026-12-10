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
---

# Intro

Two more facts:

- finite sets are countable: `Set.Finite.countable : s.Finite → s.Countable`;
- the union of two countable sets is countable (list them alternately):
  `Set.Countable.union : s.Countable → t.Countable → (s ∪ t).Countable`.

Below `s` is finite and `t` countable. Show `s ∪ t` is countable.
-/

/-- The union of a finite set and a countable set is countable. -/
theorem countable_union {α : Type} (s t : Set α) (hs : s.Finite) (ht : t.Countable) :
    (s ∪ t).Countable := by
  hint "The union rule needs both sets to be countable. What do you know about `s`?"
  hint (hidden := true) "Turn `hs : s.Finite` into `s.Countable` with `Set.Finite.countable`."
  hint (hidden := true) "Try `have hs' := Set.Finite.countable hs`."
  have hs' := Set.Finite.countable hs
  hint "Now both sets are countable."
  hint (hidden := true) "Try `exact Set.Countable.union hs' ht`."
  exact Set.Countable.union hs' ht

/-!
# Conclusion

You could also write it in one go as `hs.countable.union ht`.
-/
