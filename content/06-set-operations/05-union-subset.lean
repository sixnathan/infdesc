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
id: set-operations.union-subset
title: Proof by cases
new_theorems: Set.union_subset
disabled_theorems: Set.union_subset
disabled_tactics: simp
---

# Intro

*Using* a hypothesis `hx : x ∈ A ∪ B` means a proof by cases: either `x ∈ A` or `x ∈ B`, and you
must handle both. That's `rcases hx with ha | hb` (or `obtain ha | hb := hx`).
-/

/-- If $A \subseteq C$ and $B \subseteq C$, then $A \cup B \subseteq C$. -/
theorem setops_union_subset {α : Type} (A B C : Set α) (hA : A ⊆ C) (hB : B ⊆ C) :
    A ∪ B ⊆ C := by
  hint "Take an element of `A ∪ B`."
  intro x hx
  hint "Split into the two cases with `rcases hx with ha | hb`."
  rcases hx with ha | hb
  · hint (hidden := true) "`exact hA ha`."
    exact hA ha
  · hint (hidden := true) "`exact hB hb`."
    exact hB hb

/-!
# Conclusion

`A ∪ B` is the *smallest* set containing both `A` and `B`: any set containing both contains the
union. The library calls this `Set.union_subset`.
-/
