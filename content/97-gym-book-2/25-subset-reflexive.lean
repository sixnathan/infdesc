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
id: gym-book-2.subset-reflexive
title: ⊆ is reflexive, ⊊ is not
difficulty: 1
tags: relations sets
needs: relations
---
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- Let $X$ be a set. Then $\subseteq$ is a reflexive relation on $\mathcal{P}(X)$, but $\subsetneq$ is not. (Book, Exercise 5.1.22) -/
theorem gym_book2_subset_reflexive (X : Type*) :
    IsReflexive (fun U V : Set X => U ⊆ V) ∧ ¬ IsReflexive (fun U V : Set X => U ⊂ V) := by
  hint (hidden := true) "Every set is a subset of itself; no set is a proper subset of itself, for example $\\varnothing$."
  hint (hidden := true) "`U ⊂ V` unfolds to `U ⊆ V ∧ ¬ V ⊆ U`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro U x hx
    exact hx
  · intro h
    exact (h ∅).2 (fun x hx => hx)

/-!
# On paper
For $U \subseteq X$, every element of $U$ is an element of $U$, so $U \subseteq U$: $\subseteq$ is reflexive. But $\varnothing \subsetneq \varnothing$ would need $\varnothing \ne \varnothing$, which is false; so $\subsetneq$ is not reflexive on $\mathcal{P}(X)$ (which always contains $\varnothing$).
-/
