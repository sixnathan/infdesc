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
id: set-operations.inter-comm
title: Intersection is commutative
new_theorems: Set.inter_comm
disabled_theorems: Set.inter_comm
disabled_tactics: simp tauto
---

# Intro

Intersection doesn't care about the order of the two sets.

A shortcut from Chapter 1: `rintro ⟨h₁, h₂⟩` introduces a hypothesis that is a conjunction and
splits it in one go.
-/

/-- $A \cap B = B \cap A$. -/
theorem setops_inter_comm {α : Type} (A B : Set α) : A ∩ B = B ∩ A := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Compare their elements: `ext x`."
  ext x
  hint "Can you unfold what the two memberships mean?"
  hint (hidden := true) "Rewrite both sides with `Set.mem_inter_iff`."
  hint (hidden := true) "`rw [Set.mem_inter_iff, Set.mem_inter_iff]`."
  rw [Set.mem_inter_iff, Set.mem_inter_iff]
  hint "The goal is an `↔`. How many directions are there?"
  hint (hidden := true) "`constructor`."
  constructor
  · hint "Take the hypothesis apart, then rebuild the conjunction the other way round."
    hint (hidden := true) "`rintro ⟨ha, hb⟩` introduces and splits in one go."
    hint (hidden := true) "`rintro ⟨ha, hb⟩` then `exact ⟨hb, ha⟩`."
    rintro ⟨ha, hb⟩
    exact ⟨hb, ha⟩
  · hint "Just like the first direction."
    hint (hidden := true) "`rintro ⟨hb, ha⟩` then `exact ⟨ha, hb⟩`."
    rintro ⟨hb, ha⟩
    exact ⟨ha, hb⟩

/-!
# Conclusion

`A ∩ B = B ∩ A` because `p ∧ q ↔ q ∧ p`. The library calls it `Set.inter_comm`.
-/
