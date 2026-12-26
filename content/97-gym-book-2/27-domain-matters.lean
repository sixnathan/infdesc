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
id: gym-book-2.domain-matters
title: Reflexivity depends on the domain
difficulty: 1
tags: relations
needs: relations finite-sets
---

# Intro

Here $[n] = \{0, 1, \dots, n - 1\}$, which is `Fin n` in Lean; `(x : ℕ)` is the number underlying `x`.
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- The set $G = \{(0,0), (1,1), (2,2)\}$. -/
def G : Set (ℕ × ℕ) := {(0, 0), (1, 1), (2, 2)}

/-- Let $G = \{(0,0), (1,1), (2,2)\}$. The relation on $[3]$ with graph $G$ is reflexive, but the relation on $[4]$ with graph $G$ is not. (Book, Exercise 5.1.24) -/
theorem gym_book2_domain_matters :
    IsReflexive (fun x y : Fin 3 => ((x : ℕ), (y : ℕ)) ∈ G) ∧
      ¬ IsReflexive (fun x y : Fin 4 => ((x : ℕ), (y : ℕ)) ∈ G) := by
  hint (hidden := true) "Check the three elements of $[3]$; for $[4]$, look at $3$."
  hint (hidden := true) "For the first part, `obtain ⟨v, hv⟩ := x`, then `interval_cases v` and `simp [G]`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro x
    obtain ⟨v, hv⟩ := x
    interval_cases v <;> simp [G]
  · intro h
    have h3 := h 3
    simp [G] at h3

/-!
# On paper
The elements of $[3]$ are $0, 1, 2$, and $(0,0), (1,1), (2,2) \in G$, so each is related to itself: the relation on $[3]$ is reflexive. But $3 \in [4]$ and $(3, 3) \notin G$, so the relation on $[4]$ is not reflexive.
-/
