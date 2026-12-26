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
id: gym-logic.powerset-union
title: Power set of a union
difficulty: 3
tags: sets powerset
needs: set-operations
---
-/

/-- $\mathcal{P}(A \cup B) = \mathcal{P}(A) \cup \mathcal{P}(B)$ if and only if $A \subseteq B$ or $B \subseteq A$. -/
theorem gym_powerset_union {X : Type} (A B : Set X) :
    𝒫 (A ∪ B) = 𝒫 A ∪ 𝒫 B ↔ A ⊆ B ∨ B ⊆ A := by
  hint (hidden := true) "($\\Rightarrow$) $A \\cup B$ is an element of $\\mathcal{P}(A \\cup B)$, so it is a subset of $A$ or of $B$. ($\\Leftarrow$) If $A \\subseteq B$ then $A \\cup B = B$."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h
    hint (hidden := true) "For ($\\Rightarrow$), state `have hmem : A ∪ B ∈ 𝒫 A ∪ 𝒫 B` and prove it by rewriting with the hypothesis backwards."
    have hmem : A ∪ B ∈ 𝒫 A ∪ 𝒫 B := by
      rw [← h, Set.mem_powerset_iff]
    rcases hmem with hA | hB
    · rw [Set.mem_powerset_iff] at hA
      right
      intro x hx
      exact hA (Set.subset_union_right hx)
    · rw [Set.mem_powerset_iff] at hB
      left
      intro x hx
      exact hB (Set.subset_union_left hx)
  · rintro (hAB | hBA)
    · rw [Set.union_eq_right.mpr hAB]
      ext C
      constructor
      · intro hC
        right
        exact hC
      · rintro (hC | hC)
        · rw [Set.mem_powerset_iff] at hC ⊢
          exact Set.Subset.trans hC hAB
        · exact hC
    · rw [Set.union_eq_left.mpr hBA]
      ext C
      constructor
      · intro hC
        left
        exact hC
      · rintro (hC | hC)
        · exact hC
        · rw [Set.mem_powerset_iff] at hC ⊢
          exact Set.Subset.trans hC hBA

/-!
# On paper
($\Rightarrow$) $A \cup B \subseteq A \cup B$, so $A \cup B \in \mathcal{P}(A \cup B) = \mathcal{P}(A) \cup \mathcal{P}(B)$.
If $A \cup B \subseteq A$ then $B \subseteq A \cup B \subseteq A$; if $A \cup B \subseteq B$ then
$A \subseteq B$.

($\Leftarrow$) Say $A \subseteq B$ (the other case is symmetric). Then $A \cup B = B$, and we need
$\mathcal{P}(B) = \mathcal{P}(A) \cup \mathcal{P}(B)$. Clearly $\mathcal{P}(B)$ is contained in the
right side; and a subset of $A$ is a subset of $B$, so $\mathcal{P}(A) \subseteq \mathcal{P}(B)$.
In general only $\mathcal{P}(A) \cup \mathcal{P}(B) \subseteq \mathcal{P}(A \cup B)$ holds.
-/
