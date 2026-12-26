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
id: gym-book-2.fibres-partition
title: Fibres of a surjection
difficulty: 2
tags: relations partitions
needs: equivalence-relations injections
goal_form: intro hf
---

# Intro

A *partition* of $X$ is a set $\mathcal{A}$ of subsets of $X$ whose members are inhabited, cover $X$, and are pairwise disjoint: if $A \cap B$ is inhabited then $A = B$.
-/

/-- A partition of `X`: inhabited parts that cover `X` and do not overlap. -/
def IsPartition {X : Type*} (A : Set (Set X)) : Prop :=
  (∀ U ∈ A, U.Nonempty) ∧ (∀ x, ∃ U ∈ A, x ∈ U) ∧ (∀ U ∈ A, ∀ V ∈ A, (U ∩ V).Nonempty → U = V)

/-- Let $f : X \to Y$ be a surjection. Then $\{f^{-1}[\{b\}] \mid b \in Y\}$ is a partition of $X$. (Book, Exercise 5.2.24) -/
theorem gym_book2_fibres_partition {X Y : Type*} (f : X → Y) :
    Function.Surjective f → IsPartition (Set.range (fun b : Y => f ⁻¹' {b})) := by
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint (hidden := true) "Surjectivity is only needed to make each fibre inhabited. $x$ lies in the fibre of $f(x)$; a common point $x$ of two fibres forces $b = f(x) = c$."
  hint (hidden := true) "A member of `Set.range` can be taken apart with `rintro U ⟨b, rfl⟩`; `x ∈ f ⁻¹' {b}` means `f x = b`."
  hint (hidden := true) "Try `refine ⟨?_, ?_, ?_⟩`."
  refine ⟨?_, ?_, ?_⟩
  · rintro U ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := hf b
    exact ⟨a, ha⟩
  · intro x
    exact ⟨f ⁻¹' {f x}, ⟨f x, rfl⟩, rfl⟩
  · rintro U ⟨b, rfl⟩ V ⟨c, rfl⟩ ⟨x, hx1, hx2⟩
    have h1 : f x = b := hx1
    have h2 : f x = c := hx2
    rw [← h1, ← h2]

/-!
# On paper
Each fibre $f^{-1}[\{b\}]$ is inhabited because $f$ is surjective: some $a$ has $f(a) = b$ (this is the only use of surjectivity). They cover $X$: $x \in f^{-1}[\{f(x)\}]$. If $x \in f^{-1}[\{b\}] \cap f^{-1}[\{c\}]$ then $b = f(x) = c$, so the two fibres are equal.
-/
