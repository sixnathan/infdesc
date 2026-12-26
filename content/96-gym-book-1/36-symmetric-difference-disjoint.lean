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
id: gym-book-1.symmetric-difference-disjoint
title: "Disjoint iff symmetric difference is the union"
difficulty: 2
tags: sets symmetric-difference disjoint
needs: set-operations
---

# Intro

`symmDiff X Y` is the symmetric difference $X \triangle Y$, the elements in exactly one of $X$, $Y$. `Set.mem_symmDiff` unfolds membership: `a ∈ X ∧ a ∉ Y ∨ a ∈ Y ∧ a ∉ X`.
-/

/-- Sets $X$ and $Y$ are disjoint ($X \cap Y = \emptyset$) if and only if $X \triangle Y = X \cup Y$. (Book, Exercise 2.E.12) -/
theorem book1_symmetric_difference_disjoint {α : Type} (X Y : Set α) : X ∩ Y = ∅ ↔ symmDiff X Y = X ∪ Y := by
  hint (hidden := true) "($\\Rightarrow$) With no common elements, 'in exactly one' is the same as 'in at least one'. ($\\Leftarrow$) If $a \\in X \\cap Y$, then $a \\in X \\cup Y = X \\triangle Y$, so $a$ is not in both."
  hint (hidden := true) "Get `a ∉ X ∩ Y` (or `a ∈ symmDiff X Y`) by rewriting with the hypothesis, unfold memberships, and `tauto`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h
    ext a
    have ha : a ∉ X ∩ Y := by
      rw [h]
      exact Set.notMem_empty a
    simp only [Set.mem_symmDiff, Set.mem_union]
    simp only [Set.mem_inter_iff] at ha
    tauto
  · intro h
    ext a
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, hy⟩
    have ha : a ∈ symmDiff X Y := by
      rw [h]
      exact Or.inl hx
    rw [Set.mem_symmDiff] at ha
    tauto

/-!
# On paper
($\Rightarrow$) Assume $X \cap Y = \emptyset$. Clearly $X \triangle Y \subseteq X \cup Y$. If $a \in X \cup Y$, then $a$ is not in both sets, as $X \cap Y$ is empty, so $a$ is in exactly one: $a \in X \triangle Y$.

($\Leftarrow$) Assume $X \triangle Y = X \cup Y$ and suppose $a \in X \cap Y$. Then $a \in X \cup Y = X \triangle Y$, so $a$ is in exactly one of $X, Y$, contradicting $a \in X$ and $a \in Y$.
-/
