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
id: gym-book-1.graphs-of-squares
title: "When is x² = y² a graph?"
difficulty: 3
tags: functions graphs uniqueness
needs: finite-sets
---

# Intro

$G \subseteq X \times Y$ is the graph of a function $X \to Y$ iff $\forall x \in X, \exists! y \in Y, (x, y) \in G$ (Theorem 3.1.9).
-/

/-- $\{(x, y) \in \mathbb{R} \times \mathbb{R} \mid x^2 = y^2\}$ is not the graph of a function, but $\{(x, y) \in \mathbb{Z} \times \mathbb{N} \mid x^2 = y^2\}$ is. (Book, Exercises 3.E.29 and 3.E.30) -/
theorem book1_graphs_of_squares : ¬ (∀ x : ℝ, ∃! y : ℝ, x ^ 2 = y ^ 2) ∧ (∀ x : ℤ, ∃! y : ℕ, x ^ 2 = (y : ℤ) ^ 2) := by
  hint (hidden := true) "Over $\\mathbb{R}$, $x = 1$ has two partners $\\pm 1$. Over $\\mathbb{Z} \\times \\mathbb{N}$, the partner of $x$ is $|x|$, and nonnegative square roots are unique."
  hint (hidden := true) "`Int.natAbs_sq x : (x.natAbs : ℤ) ^ 2 = x ^ 2`. Move $y^2 = |x|^2$ to `ℕ` with `exact_mod_cast` and use `Nat.pow_left_injective`."
  hint (hidden := true) "Try `constructor`, then `intro h` and `obtain ⟨y, -, hy⟩ := h 1`."
  constructor
  · intro h
    obtain ⟨y, -, hy⟩ := h 1
    have h1 := hy 1 (by norm_num)
    have h2 := hy (-1) (by norm_num)
    linarith
  · intro x
    refine ⟨x.natAbs, (Int.natAbs_sq x).symm, ?_⟩
    intro y hy
    have h1 : (y : ℤ) ^ 2 = (x.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq x]
      exact hy.symm
    have h2 : y ^ 2 = x.natAbs ^ 2 := by exact_mod_cast h1
    exact Nat.pow_left_injective (by norm_num) h2

/-!
# On paper
Over $\mathbb{R}$: for $x = 1$, both $y = 1$ and $y = -1$ satisfy $x^2 = y^2$, so there is no unique $y$; the set is not a graph.

Over $\mathbb{Z} \times \mathbb{N}$: let $x \in \mathbb{Z}$. Then $y = |x| \in \mathbb{N}$ satisfies $y^2 = x^2$. If also $y' \in \mathbb{N}$ with $y'^2 = x^2 = y^2$, then $y = y'$ because both are nonnegative and squaring is injective on $\mathbb{N}$. So each $x$ has exactly one partner: the set is the graph of $x \mapsto |x|$.
-/
