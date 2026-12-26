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
id: gym-book-1.initial-segments
title: "Intersecting and uniting initial segments"
difficulty: 2
tags: sets indexed-families
needs: set-operations numbers
---

# Intro

Here $[n] = \{k \in \mathbb{N} \mid k < n\}$, as in the book.
-/

/-- $\bigcap_{n \in \mathbb{N}} [n] = \emptyset$ and $\bigcup_{n \in \mathbb{N}} [n] = \mathbb{N}$. (Book, Exercise 2.2.36) -/
theorem book1_initial_segments : (⋂ n : ℕ, {k : ℕ | k < n}) = ∅ ∧ (⋃ n : ℕ, {k : ℕ | k < n}) = Set.univ := by
  hint (hidden := true) "$k \\notin [k]$, so $k$ is not in the intersection; and $k \\in [k + 1]$."
  hint (hidden := true) "After `ext k`, `simp only [Set.mem_iInter, Set.mem_iUnion, …]` unfolds the indexed operations."
  hint (hidden := true) "Try `constructor`, then `ext k`."
  constructor
  · ext k
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact lt_irrefl k (h k)
  · ext k
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨k + 1, by omega⟩

/-!
# On paper
Intersection: if $k$ were in every $[n]$, in particular $k \in [k]$, i.e. $k < k$, which is false. So the intersection is empty.

Union: every $k \in \mathbb{N}$ satisfies $k < k + 1$, so $k \in [k + 1] \subseteq \bigcup_n [n]$. The other inclusion is trivial, so the union is $\mathbb{N}$.
-/
