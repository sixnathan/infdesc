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
id: set-operations.inter
title: Intersection
new_theorems: Set.mem_inter_iff
new_definitions: Set.inter
disabled_tactics: simp
blocked_theorems: Set.mem_inter
---

# Intro

The *intersection* `A ∩ B` (type `\cap` or `\inter`) consists of the elements that are in `A`
**and** in `B`:

    Set.mem_inter_iff x A B : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B

So membership of an intersection is a conjunction of two memberships.
-/

/-- If $x \in A$ and $x \in B$, then $x \in A \cap B$. -/
theorem setops_mem_inter {α : Type} (A B : Set α) (x : α) (ha : x ∈ A) (hb : x ∈ B) :
    x ∈ A ∩ B := by
  hint "What does `x ∈ A ∩ B` mean? Is there a theorem in your inventory that says?"
  hint (hidden := true) "`Set.mem_inter_iff` turns the goal into a conjunction. Rewrite with it."
  hint (hidden := true) "Try `rw [Set.mem_inter_iff]`."
  rw [Set.mem_inter_iff]
  hint "Now it's a conjunction. How do you prove one, and do you have the pieces?"
  hint (hidden := true) "`ha` and `hb` are the two halves. Use `constructor`, or build the pair
    directly."
  hint (hidden := true) "`exact ⟨ha, hb⟩`."
  exact ⟨ha, hb⟩

/-!
# Conclusion

Like set-builder membership, `x ∈ A ∩ B` is *by definition* `x ∈ A ∧ x ∈ B`, so `constructor`,
`obtain ⟨ha, hb⟩ := h` and `exact ⟨ha, hb⟩` all work even without rewriting first.
-/
