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

Two sets with the same power set must be equal. You have everything you need: double
containment, `Set.mem_powerset_iff`, and `Set.Subset.refl`.

Think first on paper. Why is `A ⊆ B` if `𝒫 A = 𝒫 B`? (Hint: which set is certainly in `𝒫 A`?)
-/

/-- $\mathcal{P}(A) = \mathcal{P}(B)$ if and only if $A = B$. -/
theorem sets_boss {α : Type} (A B : Set α) : 𝒫 A = 𝒫 B ↔ A = B := by
  hint "Prove both directions with `constructor`."
  constructor
  · intro h
    hint "Use double containment: `apply Set.Subset.antisymm`."
    apply Set.Subset.antisymm
    · hint "`A ⊆ A`, so `A ∈ 𝒫 A`. Since `𝒫 A = 𝒫 B`, also `A ∈ 𝒫 B`, which says `A ⊆ B`.
        Start with `have hA : A ⊆ A := Set.Subset.refl A`."
      have hA : A ⊆ A := Set.Subset.refl A
      hint "Rewriting *backwards* with `← Set.mem_powerset_iff` turns `hA` into `A ∈ 𝒫 A`. Then
        rewrite with `h`, and translate back with `Set.mem_powerset_iff`."
      hint (hidden := true) "`rw [← Set.mem_powerset_iff, h, Set.mem_powerset_iff] at hA`, then
        `exact hA`."
      rw [← Set.mem_powerset_iff, h, Set.mem_powerset_iff] at hA
      exact hA
    · hint "Same idea, starting from `B ⊆ B`."
      have hB : B ⊆ B := Set.Subset.refl B
      hint (hidden := true) "`rw [← Set.mem_powerset_iff, ← h, Set.mem_powerset_iff] at hB`, then
        `exact hB`."
      rw [← Set.mem_powerset_iff, ← h, Set.mem_powerset_iff] at hB
      exact hB
  · hint "If `A = B`, rewrite!"
    intro h
    hint (hidden := true) "`rw [h]`."
    rw [h]

/-!
# Conclusion

Well done: you've proved the power set operation is *injective*, a word you will meet in
Chapter 3. Next up: building new sets from old with intersections, unions and complements.
-/
