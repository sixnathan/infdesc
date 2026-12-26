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
id: gym-book-2.generated-extends
title: The generated relation extends R
difficulty: 1
tags: relations equivalence-relations
needs: relations functions
goal_form: intro h
---

# Intro

$x \sim_R y$ if there is a chain $x = a_0, a_1, \dots, a_k = y$ where each step $a_i, a_{i+1}$ is related by $R$ one way or the other.
-/

/-- `Gen R x y`: a chain `a 0 = x, …, a k = y` whose consecutive terms are related by `R` in some direction. -/
def Gen {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ k : ℕ, ∃ a : ℕ → X, a 0 = x ∧ a k = y ∧ ∀ i < k, R (a i) (a (i + 1)) ∨ R (a (i + 1)) (a i)

/-- For all $x, y \in X$: if $x \mathrel{R} y$ then $x \sim_R y$. (Book, Exercise 5.E.11) -/
theorem gym_book2_generated_extends {X : Type*} (R : X → X → Prop) (x y : X) :
    R x y → Gen R x y := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "A chain of length $1$: $a_0 = x$, $a_1 = y$."
  hint (hidden := true) "Try `refine ⟨1, fun i => if i = 0 then x else y, rfl, rfl, ?_⟩`."
  refine ⟨1, fun i => if i = 0 then x else y, rfl, rfl, ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  obtain rfl := hi0
  left
  exact h

/-!
# On paper
If $x \mathrel{R} y$, then $a_0 = x$, $a_1 = y$ is a chain of length $1$ from $x$ to $y$: its only step satisfies $a_0 \mathrel{R} a_1$. Hence $x \sim_R y$.
-/
