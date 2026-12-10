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
id: sets.empty
title: The empty set
new_theorems: Set.notMem_empty Set.empty_subset
disabled_theorems: Set.empty_subset
new_definitions: EmptyCollection
---

# Intro

The *empty set* `∅` (type `\empty`) has no elements at all: `Set.notMem_empty x` is a proof of
`x ∉ ∅`, that is, of `x ∈ ∅ → False`.

Here is a famous slightly strange fact: `∅` is a subset of *every* set.
-/

/-- The empty set is a subset of every set: $\varnothing \subseteq A$. -/
theorem sets_empty_subset {α : Type} (A : Set α) : ∅ ⊆ A := by
  hint "How do you start a subset proof?"
  hint (hidden := true) "Start as for any containment: `intro x hx`."
  intro x hx
  hint "Can `hx : x ∈ ∅` really hold? What follows from an impossible hypothesis?"
  hint (hidden := true) "`hx` is impossible, so anything follows. Switch the goal to `False` with `exfalso`."
  exfalso
  hint "Which theorem in your inventory says that nothing is in `∅`?"
  hint (hidden := true) "`Set.notMem_empty x` proves `x ∉ ∅`, so `exact Set.notMem_empty x hx`
    proves `False`."
  exact Set.notMem_empty x hx

/-!
# Conclusion

Such statements are called *vacuously true*: there is no element of `∅` that could fail to be in
`A`. The library calls this `Set.empty_subset`.
-/
