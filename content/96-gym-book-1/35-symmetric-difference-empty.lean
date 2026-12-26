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
id: gym-book-1.symmetric-difference-empty
title: "Equal sets have empty symmetric difference"
disabled_tactics: simp norm_num
difficulty: 2
tags: sets symmetric-difference
needs: set-operations
---

# Intro

`symmDiff X Y` is the symmetric difference $X \triangle Y$, the elements in exactly one of $X$, $Y$. `Set.mem_symmDiff` unfolds membership: `a ∈ X ∧ a ∉ Y ∨ a ∈ Y ∧ a ∉ X`.
-/

/-- For sets $X$ and $Y$: $X = Y$ if and only if $X \triangle Y = \emptyset$. (Book, Exercise 2.E.11) -/
theorem book1_symmetric_difference_empty {α : Type} (X Y : Set α) : X = Y ↔ symmDiff X Y = ∅ := by
  hint (hidden := true) "($\\Leftarrow$) For each $a$, $a \\notin X \\triangle Y$ means $a \\in X \\iff a \\in Y$."
  hint (hidden := true) "In ($\\Rightarrow$), `rintro rfl` replaces $Y$ by $X$. In ($\\Leftarrow$), get `a ∉ symmDiff X Y` by rewriting with the hypothesis, then `tauto`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · rintro rfl
    ext a
    rw [Set.mem_symmDiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h2 h1
      · exact h2 h1
    · intro h
      exact absurd h (Set.notMem_empty a)
  · intro h
    ext a
    have ha : a ∉ symmDiff X Y := by
      rw [h]
      exact Set.notMem_empty a
    rw [Set.mem_symmDiff] at ha
    tauto

/-!
# On paper
($\Rightarrow$) If $X = Y$, no $a$ lies in exactly one of $X, Y$, so $X \triangle X = \emptyset$.

($\Leftarrow$) Suppose $X \triangle Y = \emptyset$ and let $a$ be any object. Then $a \notin X \triangle Y$: it is not the case that $a$ is in exactly one of the sets. So $a \in X$ implies $a \in Y$ and vice versa. By extensionality $X = Y$.
-/
