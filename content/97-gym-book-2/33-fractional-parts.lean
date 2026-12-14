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
---

# Intro

A *partition* of $X$ is a set $\mathcal{A}$ of subsets of $X$ whose members are inhabited, cover $X$, and are pairwise disjoint: if $A \cap B$ is inhabited then $A = B$.
-/

/-- A partition of `X`: inhabited parts that cover `X` and do not overlap. -/
def IsPartition {X : Type*} (A : Set (Set X)) : Prop :=
  (∀ U ∈ A, U.Nonempty) ∧ (∀ x, ∃ U ∈ A, x ∈ U) ∧ (∀ U ∈ A, ∀ V ∈ A, (U ∩ V).Nonempty → U = V)

/-- The parts $A_i = \{i + n \mid n \in \mathbb{Z}\}$ for $i \in [0, 1)$. -/
def fracParts : Set (Set ℝ) := {U | ∃ i : ℝ, 0 ≤ i ∧ i < 1 ∧ U = {x | ∃ n : ℤ, x = i + n}}

/-- For $i \in [0, 1)$ let $A_i = \{i + n \mid n \in \mathbb{Z}\}$ and $\mathcal{A} = \{A_i \mid i \in [0, 1)\}$. Then $\mathcal{A}$ is a partition of $\mathbb{R}$, and two reals lie in the same part exactly when $x - y \in \mathbb{Z}$. (Book, Exercise 5.2.28) -/
theorem gym_book2_fractional_parts :
    IsPartition fracParts ∧ ∀ x y : ℝ, (∃ U ∈ fracParts, x ∈ U ∧ y ∈ U) ↔ ∃ n : ℤ, x - y = n := by
  hint (hidden := true) "$x$ lies in $A_i$ for $i = x - \\lfloor x \\rfloor$ (`Int.fract x`, with `Int.fract_nonneg`, `Int.fract_lt_one`, `Int.self_sub_floor`). If $i + n = j + m$ with $i, j \\in [0, 1)$ then $|m - n| < 1$, so $m = n$ and $i = j$."
  hint (hidden := true) "To get $m = n$ in $\\mathbb{Z}$, prove `((m - n : ℤ) : ℝ) < 1` and `-1 < ((m - n : ℤ) : ℝ)`, convert with `exact_mod_cast`, then `omega`."
  hint (hidden := true) "Try `have hcover : ∀ x : ℝ, {y : ℝ | ∃ n : ℤ, y = Int.fract x + n} ∈ fracParts ∧ x ∈ {y : ℝ | ∃ n : ℤ, y = Int.fract x + n}`."
  have hcover : ∀ x : ℝ, {y : ℝ | ∃ n : ℤ, y = Int.fract x + n} ∈ fracParts ∧
      x ∈ {y : ℝ | ∃ n : ℤ, y = Int.fract x + n} := by
    intro x
    refine ⟨⟨Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x, rfl⟩, ⌊x⌋, ?_⟩
    rw [← Int.self_sub_floor]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro U ⟨i, -, -, rfl⟩
    exact ⟨i, 0, by simp⟩
  · intro x
    exact ⟨_, (hcover x).1, (hcover x).2⟩
  · rintro U ⟨i, hi0, hi1, rfl⟩ V ⟨j, hj0, hj1, rfl⟩ ⟨x, ⟨n, hn⟩, ⟨m, hm⟩⟩
    have h1 : ((m - n : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h2 : -1 < ((m - n : ℤ) : ℝ) := by push_cast; linarith
    have h1' : m - n < 1 := by exact_mod_cast h1
    have h2' : -1 < m - n := by exact_mod_cast h2
    have hmn : m = n := by omega
    obtain rfl := hmn
    have hij : i = j := by linarith
    rw [hij]
  · intro x y
    constructor
    · rintro ⟨U, ⟨i, -, -, rfl⟩, ⟨n, hn⟩, ⟨m, hm⟩⟩
      exact ⟨n - m, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      refine ⟨_, (hcover y).1, ?_, (hcover y).2⟩
      obtain ⟨n, hn⟩ := (hcover y).2
      exact ⟨n + k, by push_cast; linarith⟩

/-!
# On paper
Each $A_i$ contains $i = i + 0$, so is inhabited. For $x \in \mathbb{R}$ let $i = x - \lfloor x \rfloor \in [0, 1)$; then $x = i + \lfloor x \rfloor \in A_i$, so $\mathcal{A}$ covers $\mathbb{R}$. If $x \in A_i \cap A_j$, say $x = i + n = j + m$, then $m - n = i - j \in (-1, 1)$; being an integer, $m - n = 0$, so $i = j$ and $A_i = A_j$.

If $x, y \in A_i$, say $x = i + n$ and $y = i + m$, then $x - y = n - m \in \mathbb{Z}$. Conversely if $x - y = k \in \mathbb{Z}$ and $y = i + m \in A_i$, then $x = i + (m + k) \in A_i$. So the equivalence relation is $x \sim y \iff x - y \in \mathbb{Z}$.
-/
