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
id: gym-book-3.proper-superset
title: "Every finite set of naturals has a proper superset"
difficulty: 2
tags: finite-sets
needs: finite-sets
---

# Intro
Stated for finite sets of natural numbers. A *proper* superset of $s$ is a set $t$ with $s \subseteq t$ and $s \neq t$.
-/

open Finset

/-- Every finite set of natural numbers is a proper subset of another finite set. (Book, Exercise 8.E.23) -/
theorem book3_proper_superset (s : Finset ℕ) : ∃ t : Finset ℕ, s ⊆ t ∧ s ≠ t := by
  hint (hidden := true) "Some natural number is missing from $s$: a set with $|s|$ elements cannot contain all of $0, \\dots, |s|$ (compare sizes with `Finset.card_le_card`)."
  hint (hidden := true) "Add a missing number $x$ to $s$: `insert x s` contains $s$ and is not equal to it."
  hint (hidden := true) "Try `have hx : ∃ x, x ∉ s := by`."
  have hx : ∃ x, x ∉ s := by
    by_contra H
    push Not at H
    have h1 : range (s.card + 1) ⊆ s := by
      intro x _
      exact H x
    have h2 := Finset.card_le_card h1
    rw [Finset.card_range] at h2
    omega
  obtain ⟨x, hx⟩ := hx
  refine ⟨insert x s, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_insert]
    right
    exact hy
  · intro h
    apply hx
    rw [h, Finset.mem_insert]
    left
    rfl

/-!
# On paper
If $s$ contained every natural number, it would contain $\{0, 1, \dots, |s|\}$, a set with $|s| + 1$ elements, which is more than
$|s|$. So some $x \notin s$. Then $t = s \cup \{x\}$ is finite and contains $s$, and $t \neq s$ because $x \in t$. Hence $s \subsetneq t$.
-/
