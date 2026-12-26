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
id: gym-book-1.powerset-difference
title: "Power set of a difference"
difficulty: 2
tags: sets powerset
needs: set-operations
---
-/

/-- For all sets $X$ and $Y$: $\mathcal{P}(X \setminus Y) \neq \mathcal{P}(X) \setminus \mathcal{P}(Y)$. (Book, Exercise 2.E.6(d): the identity is never true.) -/
theorem book1_powerset_difference {α : Type} (X Y : Set α) : 𝒫 (X \ Y) ≠ 𝒫 X \ 𝒫 Y := by
  hint (hidden := true) "Look at $\\emptyset$: it is a subset of every set."
  hint (hidden := true) "`Set.empty_subset _` proves `∅ ∈ 𝒫 S` for any `S`."
  hint (hidden := true) "Try `intro h`."
  intro h
  have he : (∅ : Set α) ∈ 𝒫 (X \ Y) := Set.empty_subset _
  rw [h] at he
  exact he.2 (Set.empty_subset Y)

/-!
# On paper
The empty set is a subset of every set, so $\emptyset \in \mathcal{P}(X \setminus Y)$. But $\emptyset \in \mathcal{P}(Y)$ too, so $\emptyset \notin \mathcal{P}(X) \setminus \mathcal{P}(Y)$. Hence the two sets differ, whatever $X$ and $Y$ are.
-/
