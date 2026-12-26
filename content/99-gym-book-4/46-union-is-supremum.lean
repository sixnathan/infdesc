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
id: gym-book-4.union-is-supremum
title: "Union and intersection as sup and inf"
difficulty: 1
tags: orders sets
needs: orders set-operations
---

# Intro

Order the subsets of $X$ by $\subseteq$. An *upper bound* of $U$ and $V$ is a set containing both, and their supremum is the least upper bound. A lower bound and the infimum are the same with $\subseteq$ the other way round.
-/

/-- For subsets $U, V$ of $X$: $U \cup V$ is the $\subseteq$-supremum of $U$ and $V$ (an upper bound below every other upper bound), and $U \cap V$ is their $\subseteq$-infimum. (Book, Exercise 12.1.12) -/
theorem book4_union_is_supremum {α : Type} (U V : Set α) :
    (U ⊆ U ∪ V ∧ V ⊆ U ∪ V ∧ ∀ W : Set α, U ⊆ W → V ⊆ W → U ∪ V ⊆ W) ∧
    (U ∩ V ⊆ U ∧ U ∩ V ⊆ V ∧ ∀ W : Set α, W ⊆ U → W ⊆ V → W ⊆ U ∩ V) := by
  hint (hidden := true) "Six parts: $U, V \\subseteq U \\cup V$; any $W$ containing both contains $U \\cup V$; and the same three for $\\cap$, the other way round."
  hint (hidden := true) "`Set.subset_union_left`, `Set.subset_union_right`, `Set.union_subset`, `Set.inter_subset_left` and `Set.inter_subset_right` do five of them. For the last, chase an element."
  hint (hidden := true) "Try `refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩`."
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact Set.subset_union_left
  · exact Set.subset_union_right
  · intro W hU hV
    exact Set.union_subset hU hV
  · exact Set.inter_subset_left
  · exact Set.inter_subset_right
  · intro W hU hV x hx
    exact ⟨hU hx, hV hx⟩

/-!
# On paper
Supremum: $U \subseteq U \cup V$ and $V \subseteq U \cup V$, so $U \cup V$ is an upper bound. If $W \supseteq U$ and $W \supseteq V$, every element of $U \cup V$ lies in $U$ or $V$, hence in $W$; so $U \cup V \subseteq W$. Infimum: $U \cap V \subseteq U$ and $U \cap V \subseteq V$; and if $W \subseteq U$, $W \subseteq V$, then every element of $W$ is in both, so $W \subseteq U \cap V$.
-/
