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
id: gym-book-2.partition-unique-part
title: Each point in exactly one part
difficulty: 2
tags: relations partitions
needs: equivalence-relations
goal_form: intro hA
---

# Intro

A *partition* of $X$ is a set $\mathcal{A}$ of subsets of $X$ whose members are inhabited, cover $X$, and are pairwise disjoint: if $A \cap B$ is inhabited then $A = B$.
-/

/-- A partition of `X`: inhabited parts that cover `X` and do not overlap. -/
def IsPartition {X : Type*} (A : Set (Set X)) : Prop :=
  (∀ U ∈ A, U.Nonempty) ∧ (∀ x, ∃ U ∈ A, x ∈ U) ∧ (∀ U ∈ A, ∀ V ∈ A, (U ∩ V).Nonempty → U = V)

/-- Let $\mathcal{A}$ be a set of inhabited subsets of $X$. Then $\mathcal{A}$ is a partition of $X$ if and only if each $x \in X$ lies in a unique $A \in \mathcal{A}$. (Book, Exercise 5.2.25) -/
theorem gym_book2_partition_unique_part {X : Type*} (A : Set (Set X)) :
    (∀ U ∈ A, U.Nonempty) → (IsPartition A ↔ ∀ x, ∃! U, U ∈ A ∧ x ∈ U) := by
  hint (hidden := true) "Try `intro hA`."
  intro hA
  hint (hidden := true) "Covering gives existence and disjointness gives uniqueness; conversely, if $x \\in U \\cap V$ then uniqueness for $x$ gives $U = V$."
  hint (hidden := true) "From `h : ∃! U, P U`, `obtain ⟨W, hW, huniq⟩ := h` gives `huniq : ∀ V, P V → V = W`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · rintro ⟨-, hcov, hdisj⟩ x
    obtain ⟨U, hU, hx⟩ := hcov x
    exact ⟨U, ⟨hU, hx⟩, fun V hV => (hdisj U hU V hV.1 ⟨x, hx, hV.2⟩).symm⟩
  · intro h
    refine ⟨hA, fun x => ?_, ?_⟩
    · obtain ⟨U, hU, -⟩ := h x
      exact ⟨U, hU.1, hU.2⟩
    · rintro U hU V hV ⟨x, hxU, hxV⟩
      obtain ⟨W, -, hW⟩ := h x
      rw [hW U ⟨hU, hxU⟩, hW V ⟨hV, hxV⟩]

/-!
# On paper
($\Rightarrow$) Let $x \in X$. Since $\mathcal{A}$ covers $X$, $x \in U$ for some $U \in \mathcal{A}$. If also $x \in V \in \mathcal{A}$, then $U \cap V$ is inhabited, so $U = V$ by disjointness. ($\Leftarrow$) The parts are inhabited by assumption. Each $x$ lies in some part, so $\mathcal{A}$ covers $X$. If $U, V \in \mathcal{A}$ share a point $x$, then both are the unique part containing $x$, so $U = V$.
-/
