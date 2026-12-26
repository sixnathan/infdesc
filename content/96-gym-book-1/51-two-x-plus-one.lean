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
id: gym-book-1.two-x-plus-one
title: "Is 2x + 1 surjective?"
difficulty: 2
tags: surjective
needs: injections
---

# Intro

`Set.SurjOn f univ S` says every element of $S$ is a value of $f$: this is surjectivity onto the odd integers.
-/

/-- $f(x) = 2x + 1$ is surjective as a map $\mathbb{Z} \to \{\text{odd integers}\}$, not surjective as a map $\mathbb{Z} \to \mathbb{Z}$, and surjective as a map $\mathbb{Q} \to \mathbb{Q}$ and $\mathbb{R} \to \mathbb{R}$. (Book, Exercise 3.2.12) -/
theorem book1_two_x_plus_one : Set.SurjOn (fun x : ℤ ↦ 2 * x + 1) Set.univ {y | Odd y} ∧
    ¬ Function.Surjective (fun x : ℤ ↦ 2 * x + 1) ∧ Function.Surjective (fun x : ℚ ↦ 2 * x + 1) ∧
    Function.Surjective (fun x : ℝ ↦ 2 * x + 1) := by
  hint (hidden := true) "An odd integer is $2k + 1$ by definition. Over $\\mathbb{Z}$, $0$ is not of the form $2x + 1$. Over $\\mathbb{Q}$ and $\\mathbb{R}$, solve: $x = \\frac{y - 1}{2}$."
  hint (hidden := true) "`omega` refutes $2x + 1 = 0$ over `ℤ`; `ring` checks the preimage over `ℚ` and `ℝ`."
  hint (hidden := true) "Try `refine ⟨?_, ?_, ?_, ?_⟩`."
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro y ⟨k, rfl⟩
    exact ⟨k, trivial, rfl⟩
  · intro h
    obtain ⟨x, hx⟩ := h 0
    have hx' : 2 * x + 1 = 0 := hx
    omega
  · intro y
    exact ⟨(y - 1) / 2, by ring⟩
  · intro y
    exact ⟨(y - 1) / 2, by ring⟩

/-!
# On paper
(a) Every odd integer is $2k + 1 = f(k)$ for some $k \in \mathbb{Z}$, so $f$ maps onto the odd integers.

(b) $0 \in \mathbb{Z}$ is not a value: $2x + 1 = 0$ would make $0$ odd. So $f : \mathbb{Z} \to \mathbb{Z}$ is not surjective.

(c, d) For $y \in \mathbb{Q}$ (or $\mathbb{R}$), $x = \frac{y - 1}{2}$ lies in the same set and $f(x) = y - 1 + 1 = y$. So $f$ is surjective there.
-/
