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
id: gym-logic.powerset-inter
title: Power set of an intersection
difficulty: 1
tags: sets powerset
needs: set-operations
---
-/

/-- $\mathcal{P}(A \cap B) = \mathcal{P}(A) \cap \mathcal{P}(B)$. -/
theorem gym_powerset_inter {X : Type} (A B : Set X) : 𝒫 (A ∩ B) = 𝒫 A ∩ 𝒫 B := by
  hint (hidden := true) "Take a set $C$: $C \\subseteq A \\cap B$ exactly when $C \\subseteq A$ and $C \\subseteq B$."
  hint (hidden := true) "Try `ext C`."
  ext C
  rw [Set.mem_inter_iff, Set.mem_powerset_iff, Set.mem_powerset_iff, Set.mem_powerset_iff]
  constructor
  · intro h
    constructor
    · intro x hx
      exact (h hx).1
    · intro x hx
      exact (h hx).2
  · rintro ⟨hA, hB⟩ x hx
    exact ⟨hA hx, hB hx⟩

/-!
# On paper
Let $C$ be a set. If $C \subseteq A \cap B$, every element of $C$ is in $A$ and in $B$, so
$C \subseteq A$ and $C \subseteq B$, i.e. $C \in \mathcal{P}(A) \cap \mathcal{P}(B)$. Conversely, if
$C \subseteq A$ and $C \subseteq B$, each $x \in C$ lies in $A$ and in $B$, hence in $A \cap B$; so
$C \in \mathcal{P}(A \cap B)$. The two sets have the same elements, so they are equal.
-/
