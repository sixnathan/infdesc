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
id: gym-book-1.intersection-distributes-symmetric-difference
title: "Intersection distributes over symmetric difference"
difficulty: 1
tags: sets symmetric-difference
needs: set-operations
---

# Intro

`symmDiff X Y` is the symmetric difference $X \triangle Y$, the elements in exactly one of $X$, $Y$. `Set.mem_symmDiff` unfolds membership: `a ∈ X ∧ a ∉ Y ∨ a ∈ Y ∧ a ∉ X`.
-/

/-- $X \cap (Y \triangle Z) = (X \cap Y) \triangle (X \cap Z)$ for all sets $X, Y, Z$. (Book, Exercise 2.E.14) -/
theorem book1_intersection_distributes_symmetric_difference {α : Type} (X Y Z : Set α) : X ∩ symmDiff Y Z = symmDiff (X ∩ Y) (X ∩ Z) := by
  hint (hidden := true) "If $a \\notin X$, both sides exclude $a$. If $a \\in X$, both sides say $a$ is in exactly one of $Y, Z$."
  hint (hidden := true) "Try `ext a`, then `simp only [Set.mem_inter_iff, Set.mem_symmDiff]` and `tauto`."
  ext a
  simp only [Set.mem_inter_iff, Set.mem_symmDiff]
  tauto

/-!
# On paper
Fix $a$. If $a \notin X$, then $a$ is in neither $X \cap Y$ nor $X \cap Z$, so it is in neither side. If $a \in X$, then $a \in X \cap Y$ iff $a \in Y$, and $a \in X \cap Z$ iff $a \in Z$; so $a$ is in the right side iff it is in exactly one of $Y, Z$, iff $a \in Y \triangle Z$, iff $a$ is in the left side.
-/
