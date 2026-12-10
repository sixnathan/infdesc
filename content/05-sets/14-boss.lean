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
id: sets.boss
title: "Boss: equal power sets"
disabled_tactics: simp
---

# Intro

Two sets with the same power set must be equal. You have everything you need from this world.

Think first on paper. Why is `A ⊆ B` if `𝒫 A = 𝒫 B`?
-/

/-- $\mathcal{P}(A) = \mathcal{P}(B)$ if and only if $A = B$. -/
theorem sets_boss {α : Type} (A B : Set α) : 𝒫 A = 𝒫 B ↔ A = B := by
  hint "The goal is an `↔`. How do you start?"
  hint (hidden := true) "Prove both directions with `constructor`."
  constructor
  · hint "Assume `𝒫 A = 𝒫 B`."
    hint (hidden := true) "Try `intro h`."
    intro h
    hint "How can you prove an equality of sets by splitting it into two containments?"
    hint (hidden := true) "Use double containment: `apply Set.Subset.antisymm`."
    apply Set.Subset.antisymm
    · hint "Which set is certainly in `𝒫 A`? What does `h` then tell you about it?"
      hint (hidden := true) "`A ⊆ A`, so `A ∈ 𝒫 A`. Since `𝒫 A = 𝒫 B`, also `A ∈ 𝒫 B`, which says
        `A ⊆ B`."
      hint (hidden := true) "Start with `have hA : A ⊆ A := Set.Subset.refl A`."
      have hA : A ⊆ A := Set.Subset.refl A
      hint "Turn `hA` into a statement about `𝒫 A`, then use `h`."
      hint (hidden := true) "Rewriting *backwards* with `← Set.mem_powerset_iff` turns `hA` into `A ∈ 𝒫 A`. Then
        rewrite with `h`, and translate back with `Set.mem_powerset_iff`."
      hint (hidden := true) "`rw [← Set.mem_powerset_iff, h, Set.mem_powerset_iff] at hA`, then
        `exact hA`."
      rw [← Set.mem_powerset_iff, h, Set.mem_powerset_iff] at hA
      exact hA
    · hint "Same idea, the other way round."
      hint (hidden := true) "Start from `have hB : B ⊆ B := Set.Subset.refl B`."
      have hB : B ⊆ B := Set.Subset.refl B
      hint "Turn `hB` into a statement about `𝒫 B`, then use `h` backwards."
      hint (hidden := true) "`rw [← Set.mem_powerset_iff, ← h, Set.mem_powerset_iff] at hB`, then
        `exact hB`."
      rw [← Set.mem_powerset_iff, ← h, Set.mem_powerset_iff] at hB
      exact hB
  · hint "Assume `A = B`. How can you use an equation?"
    hint (hidden := true) "Try `intro h`; then rewrite with it."
    intro h
    hint (hidden := true) "`rw [h]`."
    rw [h]

/-!
# Conclusion

Well done: you've proved the power set operation is *injective*, a word you will meet in
Chapter 3. Next up: building new sets from old with intersections, unions and complements.
-/
