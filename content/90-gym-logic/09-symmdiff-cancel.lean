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
id: gym-logic.symmdiff-cancel
title: Cancelling a symmetric difference
difficulty: 2
tags: sets
needs: set-operations
goal_form: intro h
---

# Intro

The *symmetric difference* of $A$ and $C$ is $A \mathbin{\triangle} C = (A \setminus C) \cup (C \setminus A)$:
the elements in exactly one of them.
-/

/-- If $A \mathbin{\triangle} C = B \mathbin{\triangle} C$ then $A = B$. -/
theorem gym_symmdiff_cancel {X : Type} (A B C : Set X) :
    (A \ C) ∪ (C \ A) = (B \ C) ∪ (C \ B) → A = B := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Fix $x$. If $x \\notin C$, then $x \\in A \\triangle C \\iff x \\in A$; if $x \\in C$, then $x \\in A \\triangle C \\iff x \\notin A$. Either way, compare."
  hint (hidden := true) "Try `ext x`."
  ext x
  hint (hidden := true) "Take an element $x$ and read off what `h` says about it: `Set.ext_iff.mp h x`."
  have hx := Set.ext_iff.mp h x
  simp only [Set.mem_union, Set.mem_sdiff] at hx
  by_cases hc : x ∈ C
  · constructor
    · intro ha
      by_contra hb
      have : x ∈ C ∧ x ∉ A := hx.mpr (Or.inr ⟨hc, hb⟩) |>.resolve_left (fun h' => h'.2 hc)
      exact this.2 ha
    · intro hb
      by_contra ha
      have : x ∈ C ∧ x ∉ B := hx.mp (Or.inr ⟨hc, ha⟩) |>.resolve_left (fun h' => h'.2 hc)
      exact this.2 hb
  · constructor
    · intro ha
      rcases hx.mp (Or.inl ⟨ha, hc⟩) with hb | hcb
      · exact hb.1
      · exact absurd hcb.1 hc
    · intro hb
      rcases hx.mpr (Or.inl ⟨hb, hc⟩) with ha | hca
      · exact ha.1
      · exact absurd hca.1 hc

/-!
# On paper
Let $x$ be any element. If $x \notin C$, then $x \in A \mathbin{\triangle} C$ exactly when
$x \in A$, and $x \in B \mathbin{\triangle} C$ exactly when $x \in B$; since the two symmetric
differences are equal, $x \in A \iff x \in B$. If $x \in C$, then $x \in A \mathbin{\triangle} C$
exactly when $x \notin A$, and likewise for $B$; so $x \notin A \iff x \notin B$, i.e.
$x \in A \iff x \in B$. Hence $A$ and $B$ have the same elements.
-/
