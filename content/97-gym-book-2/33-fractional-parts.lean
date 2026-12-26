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
id: gym-book-2.fractional-parts
title: Partitioning ℝ by fractional part
difficulty: 3
tags: relations partitions floor
needs: equivalence-relations finite-sets
goal_form: intro hfl
---

# Intro

A *partition* of $X$ is a set $\mathcal{A}$ of subsets of $X$ whose members are inhabited, cover $X$, and are pairwise disjoint: if $A \cap B$ is inhabited then $A = B$.
-/

/-- A partition of `X`: inhabited parts that cover `X` and do not overlap. -/
def IsPartition {X : Type*} (A : Set (Set X)) : Prop :=
  (∀ U ∈ A, U.Nonempty) ∧ (∀ x, ∃ U ∈ A, x ∈ U) ∧ (∀ U ∈ A, ∀ V ∈ A, (U ∩ V).Nonempty → U = V)

/-- The parts $A_i = \{i + n \mid n \in \mathbb{Z}\}$ for $i \in [0, 1)$. -/
def fracParts : Set (Set ℝ) := {U | ∃ i : ℝ, 0 ≤ i ∧ i < 1 ∧ U = {x | ∃ n : ℤ, x = i + n}}

/-- For $i \in [0, 1)$ let $A_i = \{i + n \mid n \in \mathbb{Z}\}$ and $\mathcal{A} = \{A_i \mid i \in [0, 1)\}$. Given that every real $x$ has an integer $n$ with $n \le x < n + 1$, $\mathcal{A}$ is a partition of $\mathbb{R}$, and two reals lie in the same part exactly when $x - y \in \mathbb{Z}$. (Book, Exercise 5.2.28) -/
theorem gym_book2_fractional_parts :
    (∀ x : ℝ, ∃ n : ℤ, (n : ℝ) ≤ x ∧ x < n + 1) → (IsPartition fracParts ∧ ∀ x y : ℝ, (∃ U ∈ fracParts, x ∈ U ∧ y ∈ U) ↔ ∃ n : ℤ, x - y = n) := by
  hint (hidden := true) "Try `intro hfl`."
  intro hfl
  hint (hidden := true) "If $n \\le x < n + 1$, then $x$ lies in $A_i$ for $i = x - n \\in [0, 1)$. If $i + n = j + m$ with $i, j \\in [0, 1)$ then $|m - n| < 1$, so $m = n$ and $i = j$."
  hint (hidden := true) "Try `have hcover : ∀ x : ℝ, ∃ U ∈ fracParts, x ∈ U` first: take `obtain ⟨n, hn1, hn2⟩ := hfl x` and `use {y : ℝ | ∃ k : ℤ, y = (x - n) + k}`."
  hint (hidden := true) "To get $m = n$ in $\\mathbb{Z}$, prove `((m - n : ℤ) : ℝ) < 1` and `-1 < ((m - n : ℤ) : ℝ)`, convert with `exact_mod_cast`, then `omega`."
  have hcover : ∀ x : ℝ, ∃ U ∈ fracParts, x ∈ U := by
    intro x
    obtain ⟨n, hn1, hn2⟩ := hfl x
    use {y : ℝ | ∃ k : ℤ, y = (x - n) + k}
    constructor
    · use x - n
      constructor
      · linarith
      · constructor
        · linarith
        · rfl
    · use n
      ring
  constructor
  · constructor
    · rintro U ⟨i, hi0, hi1, rfl⟩
      use i
      use 0
      simp
    · constructor
      · exact hcover
      · rintro U ⟨i, hi0, hi1, rfl⟩ V ⟨j, hj0, hj1, rfl⟩ ⟨x, ⟨n, hn⟩, ⟨m, hm⟩⟩
        have h1 : ((m - n : ℤ) : ℝ) < 1 := by
          push_cast
          linarith
        have h2 : -1 < ((m - n : ℤ) : ℝ) := by
          push_cast
          linarith
        have h1' : m - n < 1 := by exact_mod_cast h1
        have h2' : -1 < m - n := by exact_mod_cast h2
        have hmn : m = n := by omega
        rw [hmn] at hm
        have hij : i = j := by linarith
        rw [hij]
  · intro x y
    constructor
    · rintro ⟨U, ⟨i, hi0, hi1, rfl⟩, ⟨n, hn⟩, ⟨m, hm⟩⟩
      use n - m
      push_cast
      linarith
    · rintro ⟨k, hk⟩
      obtain ⟨U, ⟨i, hi0, hi1, rfl⟩, ⟨m, hm⟩⟩ := hcover y
      use {z : ℝ | ∃ n : ℤ, z = i + n}
      constructor
      · use i
      · constructor
        · use m + k
          push_cast
          linarith
        · use m

/-!
# On paper
Each $A_i$ contains $i = i + 0$, so is inhabited. For $x \in \mathbb{R}$ take $n \in \mathbb{Z}$ with $n \le x < n + 1$ and let $i = x - n \in [0, 1)$; then $x = i + n \in A_i$, so $\mathcal{A}$ covers $\mathbb{R}$. If $x \in A_i \cap A_j$, say $x = i + n = j + m$, then $m - n = i - j \in (-1, 1)$; being an integer, $m - n = 0$, so $i = j$ and $A_i = A_j$.

If $x, y \in A_i$, say $x = i + n$ and $y = i + m$, then $x - y = n - m \in \mathbb{Z}$. Conversely if $x - y = k \in \mathbb{Z}$ and $y = i + m \in A_i$, then $x = i + (m + k) \in A_i$. So the equivalence relation is $x \sim y \iff x - y \in \mathbb{Z}$.
-/
