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
id: gym-book-2.generated-smallest
title: The smallest equivalence containing R
difficulty: 2
tags: relations equivalence-relations
needs: equivalence-relations induction
goal_form: intro hE hRE
---

# Intro

$x \sim_R y$ if there is a chain $x = a_0, a_1, \dots, a_k = y$ where each step $a_i, a_{i+1}$ is related by $R$ one way or the other.
-/

/-- `Gen R x y`: a chain `a 0 = x, …, a k = y` whose consecutive terms are related by `R` in some direction. -/
def Gen {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ k : ℕ, ∃ a : ℕ → X, a 0 = x ∧ a k = y ∧ ∀ i < k, R (a i) (a (i + 1)) ∨ R (a (i + 1)) (a i)

/-- If $\approx$ is an equivalence relation on $X$ with $x \mathrel{R} y \Rightarrow x \approx y$ for all $x, y$, then $x \sim_R y \Rightarrow x \approx y$ for all $x, y$. (Book, Exercise 5.E.12) -/
theorem gym_book2_generated_smallest {X : Type*} (R E : X → X → Prop) :
    Equivalence E → (∀ x y, R x y → E x y) → ∀ x y, Gen R x y → E x y := by
  hint (hidden := true) "Try `intro hE hRE`."
  intro hE hRE
  hint (hidden := true) "Walk along the chain: prove $a_0 \\approx a_j$ for every $j \\le k$ by induction on $j$, using symmetry for backward steps and transitivity."
  hint (hidden := true) "After `rintro x y ⟨k, a, rfl, rfl, hs⟩`, prove `∀ j ≤ k, E (a 0) (a j)`."
  hint (hidden := true) "Try `rintro x y ⟨k, a, rfl, rfl, hs⟩`."
  rintro x y ⟨k, a, rfl, rfl, hs⟩
  have h : ∀ j ≤ k, E (a 0) (a j) := by
    intro j
    induction j with
    | zero => intro _; exact hE.refl _
    | succ j ih =>
      intro hj
      have step : E (a j) (a (j + 1)) := by
        rcases hs j (by omega) with h | h
        · exact hRE _ _ h
        · exact hE.symm (hRE _ _ h)
      exact hE.trans (ih (by omega)) step
  exact h k le_rfl

/-!
# On paper
Let $a_0, \dots, a_k$ be a chain from $x$ to $y$. We show $a_0 \approx a_j$ for $j \le k$ by induction on $j$. For $j = 0$ this is reflexivity. If $a_0 \approx a_j$ and $j < k$, then $a_j \mathrel{R} a_{j+1}$ or $a_{j+1} \mathrel{R} a_j$; either way $a_j \approx a_{j+1}$ (by the hypothesis, and symmetry of $\approx$ in the second case), so $a_0 \approx a_{j+1}$ by transitivity. Taking $j = k$ gives $x \approx y$.
-/
