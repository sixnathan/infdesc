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
id: gym-book-1.symmetric-difference-forms
title: "Two forms of symmetric difference"
difficulty: 1
tags: sets symmetric-difference
needs: set-operations
---

# Intro

`symmDiff X Y` is the symmetric difference $X \triangle Y$, the elements in exactly one of $X$, $Y$. `Set.mem_symmDiff` unfolds membership: `a ∈ X ∧ a ∉ Y ∨ a ∈ Y ∧ a ∉ X`.
-/

/-- $X \triangle Y = (X \setminus Y) \cup (Y \setminus X) = (X \cup Y) \setminus (X \cap Y)$ for all sets $X$ and $Y$. (Book, Exercise 2.E.9) -/
theorem book1_symmetric_difference_forms {α : Type} (X Y : Set α) :
    symmDiff X Y = (X \ Y) ∪ (Y \ X) ∧ symmDiff X Y = (X ∪ Y) \ (X ∩ Y) := by
  hint (hidden := true) "Fix an element $a$; each side says '$a$ is in exactly one of $X$, $Y$'. After unfolding, it is propositional logic."
  hint (hidden := true) "Use `ext a`, unfold with `simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]`, then `tauto`."
  hint (hidden := true) "Try `constructor`, then `ext a`."
  constructor
  · ext a
    rw [Set.mem_symmDiff]
    rfl
  · ext a
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    tauto

/-!
# On paper
Let $a$ be any object. $a \in X \triangle Y$ means $a \in X$ or $a \in Y$, but not both: that is, ($a \in X$ and $a \notin Y$) or ($a \in Y$ and $a \notin X$), which is $a \in (X \setminus Y) \cup (Y \setminus X)$. It is also ($a \in X$ or $a \in Y$) and not ($a \in X$ and $a \in Y$), which is $a \in (X \cup Y) \setminus (X \cap Y)$. By extensionality the three sets are equal.
-/
