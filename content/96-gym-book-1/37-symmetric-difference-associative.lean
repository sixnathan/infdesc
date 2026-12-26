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
id: gym-book-1.symmetric-difference-associative
title: "Symmetric difference is associative"
difficulty: 1
tags: sets symmetric-difference
needs: set-operations
---

# Intro

`symmDiff X Y` is the symmetric difference $X \triangle Y$, the elements in exactly one of $X$, $Y$. `Set.mem_symmDiff` unfolds membership: `a ∈ X ∧ a ∉ Y ∨ a ∈ Y ∧ a ∉ X`.
-/

/-- $X \triangle (Y \triangle Z) = (X \triangle Y) \triangle Z$ for all sets $X, Y, Z$. (Book, Exercise 2.E.13) -/
theorem book1_symmetric_difference_associative {α : Type} (X Y Z : Set α) : symmDiff X (symmDiff Y Z) = symmDiff (symmDiff X Y) Z := by
  hint (hidden := true) "Both sides contain $a$ exactly when $a$ lies in an odd number of $X, Y, Z$. Fix $a$ and check the eight cases, or let `tauto` do it."
  hint (hidden := true) "Try `ext a`, then `simp only [Set.mem_symmDiff]` and `tauto`."
  ext a
  simp only [Set.mem_symmDiff]
  tauto

/-!
# On paper
Fix an object $a$ and say how many of $X, Y, Z$ contain it. By definition, $a \in U \triangle V$ iff exactly one of '$a \in U$', '$a \in V$' holds, i.e. the number of them that hold is odd. Applying this twice, $a \in X \triangle (Y \triangle Z)$ iff $[a \in X] + [a \in Y] + [a \in Z]$ is odd, and the same holds for $(X \triangle Y) \triangle Z$. (Equivalently: check the eight cases of membership.) So the sets have the same elements.
-/
