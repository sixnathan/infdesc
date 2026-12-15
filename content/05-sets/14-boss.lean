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
title: "Equal power sets"
disabled_tactics: simp
---

# Intro

Two sets with the same power set are equal. Before typing, work out on paper why `𝒫 A = 𝒫 B`
forces `A ⊆ B`.
-/

/-- $\mathcal{P}(A) = \mathcal{P}(B)$ if and only if $A = B$. -/
theorem sets_equal_power_sets {α : Type} (A B : Set α) : 𝒫 A = 𝒫 B ↔ A = B := by
  hint "The goal is an `↔`. How do you start?"
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Assume `𝒫 A = 𝒫 B`."
    hint (hidden := true) "Try `intro h`."
    intro h
    hint "How do you split a set equality into two containments?"
    hint (hidden := true) "Try `apply Set.Subset.antisymm`."
    apply Set.Subset.antisymm
    · hint "Which set is surely in `𝒫 A`? What does `h` say then?"
      hint (hidden := true) "`A ∈ 𝒫 A`, so `A ∈ 𝒫 B`, so `A ⊆ B`."
      hint (hidden := true) "Try `have hA : A ⊆ A := Set.Subset.refl A`."
      have hA : A ⊆ A := Set.Subset.refl A
      hint "Turn `hA` into a statement about `𝒫 A`, then use `h`."
      hint (hidden := true) "Rewrite backwards with `← Set.mem_powerset_iff`, then with `h`."
      hint (hidden := true) "Try `rw [← Set.mem_powerset_iff, h, Set.mem_powerset_iff] at hA`, then `exact hA`."
      rw [← Set.mem_powerset_iff, h, Set.mem_powerset_iff] at hA
      exact hA
    · hint "Same idea, the other way round."
      hint (hidden := true) "Try `have hB : B ⊆ B := Set.Subset.refl B`."
      have hB : B ⊆ B := Set.Subset.refl B
      hint "Turn `hB` into a statement about `𝒫 B`, then use `h` backwards."
      hint (hidden := true) "Try `rw [← Set.mem_powerset_iff, ← h, Set.mem_powerset_iff] at hB`, then `exact hB`."
      rw [← Set.mem_powerset_iff, ← h, Set.mem_powerset_iff] at hB
      exact hB
  · hint "Assume `A = B`. How can you use an equation?"
    hint (hidden := true) "Try `intro h`."
    intro h
    hint (hidden := true) "Try `rw [h]`."
    rw [h]

/-!
# Conclusion

The power set operation is *injective*: different sets have different power sets.

# On paper
($\Rightarrow$) Suppose $\mathcal{P}(A) = \mathcal{P}(B)$. We prove $A = B$ by double containment. Since $A \subseteq A$, we have $A \in \mathcal{P}(A) = \mathcal{P}(B)$, so $A \subseteq B$. Symmetrically, $B \in \mathcal{P}(B) = \mathcal{P}(A)$, so $B \subseteq A$. Hence $A = B$.

($\Leftarrow$) If $A = B$, then $\mathcal{P}(A) = \mathcal{P}(B)$, since they are the power set of the same set.
-/
