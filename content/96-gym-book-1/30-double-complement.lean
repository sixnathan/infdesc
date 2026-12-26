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
id: gym-book-1.double-complement
title: "Complement of a complement"
difficulty: 2
tags: sets complement
disabled_tactics: simp norm_num
needs: set-operations
---
-/

/-- For sets $X$ and $A$: $X \setminus (X \setminus A) = X \cap A$. Hence $A \subseteq X$ if and only if $X \setminus (X \setminus A) = A$. (Book, Exercise 2.2.43) -/
theorem book1_double_complement {α : Type} (X A : Set α) : X \ (X \ A) = X ∩ A ∧ (A ⊆ X ↔ X \ (X \ A) = A) := by
  hint (hidden := true) "First prove the identity by double containment (one direction needs `by_contra`), then rewrite with it: $A \\subseteq X$ iff $X \\cap A = A$."
  hint (hidden := true) "State the identity with `have h : X \\ (X \\ A) = X ∩ A`, then `refine ⟨h, ?_⟩` and `rw [h]`."
  hint (hidden := true) "Try `have h : X \\ (X \\ A) = X ∩ A := by`, then `ext x`."
  have h : X \ (X \ A) = X ∩ A := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      by_contra ha
      exact hn ⟨hx, ha⟩
    · rintro ⟨hx, ha⟩
      exact ⟨hx, fun h ↦ h.2 ha⟩
  refine ⟨h, ?_⟩
  rw [h]
  constructor
  · intro hAX
    ext x
    exact ⟨fun hx ↦ hx.2, fun ha ↦ ⟨hAX ha, ha⟩⟩
  · intro he x ha
    rw [← he] at ha
    exact ha.1

/-!
# On paper
Identity. If $x \in X$ and $x \notin X \setminus A$, then $x \in A$, for otherwise $x \in X \setminus A$; so $x \in X \cap A$. Conversely if $x \in X \cap A$ then $x \in X$ and $x \notin X \setminus A$ (as $x \in A$).

Consequence. By the identity, the condition says $X \cap A = A$. If $A \subseteq X$, every $a \in A$ lies in $X \cap A$, so $X \cap A = A$. Conversely, if $X \cap A = A$, then each $a \in A$ lies in $X \cap A$, so $a \in X$.
-/
