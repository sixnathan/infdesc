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
id: gym-book-1.every-map-is-characteristic
title: "Every map to {0, 1} is a characteristic function"
difficulty: 2
tags: functions preimages characteristic-functions
needs: functions
goal_form: intro hf
---

# Intro

`χ A x = if x ∈ A then 1 else 0`, in `ℕ`. Use `unfold χ`, `by_cases`, and `ite_eq_left` / `ite_eq_right`. Here $f$ is `f : X → ℕ` with values $0$ or $1$.
-/

open Classical in
/-- The characteristic function of a set `A`: `1` on `A` and `0` elsewhere. -/
noncomputable def χ {X : Type} (A : Set X) (x : X) : ℕ := if x ∈ A then 1 else 0

/-- Every function $f : X \to \{0, 1\}$ is the characteristic function of $f^{-1}[\{1\}]$. (Book, Exercise 3.1.41) -/
theorem book1_every_map_is_characteristic {X : Type} (f : X → ℕ) :
    (∀ x, f x = 0 ∨ f x = 1) → f = χ (f ⁻¹' {1}) := by
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint (hidden := true) "Compare $f(x)$ and $\\chi(x)$ in the two cases $f(x) = 0$ and $f(x) = 1$."
  hint (hidden := true) "`x ∈ f ⁻¹' {1}` is by definition `f x = 1`, so `have hx : x ∈ f ⁻¹' {1} := h` works."
  hint (hidden := true) "Try `funext x`, then `unfold χ` and `rcases hf x with h | h`."
  funext x
  unfold χ
  rcases hf x with h | h
  · have hx : x ∉ f ⁻¹' {1} := by
      intro hx
      have h1 : f x = 1 := hx
      omega
    rw [ite_eq_right hx, h]
  · have hx : x ∈ f ⁻¹' {1} := h
    rw [ite_eq_left hx, h]

/-!
# On paper
Let $A = f^{-1}[\{1\}] = \{x \in X \mid f(x) = 1\}$ and let $x \in X$. If $f(x) = 1$, then $x \in A$ and $\chi_A(x) = 1 = f(x)$. If $f(x) = 0$, then $x \notin A$ and $\chi_A(x) = 0 = f(x)$. Since $f(x) \in \{0, 1\}$ these are all cases, so $f = \chi_A$.
-/
