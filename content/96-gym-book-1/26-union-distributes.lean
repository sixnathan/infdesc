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
id: gym-book-1.union-distributes
title: "Union distributes over intersection"
difficulty: 1
tags: sets
needs: set-operations
---
-/

/-- For all sets $X, Y, Z$: $X \cup (Y \cap Z) = (X \cup Y) \cap (X \cup Z)$. (Book, Exercise 2.2.28) -/
theorem book1_union_distributes {α : Type} (X Y Z : Set α) : X ∪ (Y ∩ Z) = (X ∪ Y) ∩ (X ∪ Z) := by
  hint (hidden := true) "Double containment. For $\\supseteq$, consider the four cases of $a \\in (X \\cup Y) \\cap (X \\cup Z)$."
  hint (hidden := true) "`rintro ⟨h1 | h1, h2 | h2⟩` produces the four cases at once."
  hint (hidden := true) "Try `ext a`, then `constructor`."
  ext a
  constructor
  · rintro (h | ⟨hy, hz⟩)
    · exact ⟨Or.inl h, Or.inl h⟩
    · exact ⟨Or.inr hy, Or.inr hz⟩
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2⟩

/-!
# On paper
($\subseteq$) If $a \in X$, then $a \in X \cup Y$ and $a \in X \cup Z$. If $a \in Y \cap Z$, then $a \in Y \subseteq X \cup Y$ and $a \in Z \subseteq X \cup Z$.

($\supseteq$) Let $a \in X \cup Y$ and $a \in X \cup Z$. If $a \in X$ (from either), then $a \in X \cup (Y \cap Z)$. Otherwise $a \in Y$ and $a \in Z$, so $a \in Y \cap Z$.
-/
