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
id: gym-book-2.generated-subsets
title: Generating from ⊆
difficulty: 1
tags: relations equivalence-relations sets
needs: relations functions strong-induction
---

# Intro

$x \sim_R y$ if there is a chain $x = a_0, a_1, \dots, a_k = y$ where each step $a_i, a_{i+1}$ is related by $R$ one way or the other.
-/

/-- `Gen R x y`: a chain `a 0 = x, …, a k = y` whose consecutive terms are related by `R` in some direction. -/
def Gen {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ k : ℕ, ∃ a : ℕ → X, a 0 = x ∧ a k = y ∧ ∀ i < k, R (a i) (a (i + 1)) ∨ R (a (i + 1)) (a i)

/-- Let $R$ be the subset relation on $\mathcal{P}(X)$. Then $U \sim_R V$ for all $U, V \subseteq X$. (Book, Exercise 5.E.8) -/
theorem gym_book2_generated_subsets {X : Type*} (U V : Set X) :
    Gen (fun A B : Set X => A ⊆ B) U V := by
  hint (hidden := true) "Go through $\\varnothing$: $U \\supseteq \\varnothing \\subseteq V$."
  hint (hidden := true) "Use the chain `fun i => if i = 0 then U else if i = 1 then ∅ else V` of length `2`, and `interval_cases i`."
  hint (hidden := true) "Try `refine ⟨2, fun i => if i = 0 then U else if i = 1 then ∅ else V, rfl, rfl, ?_⟩`."
  refine ⟨2, fun i => if i = 0 then U else if i = 1 then ∅ else V, rfl, rfl, ?_⟩
  intro i hi
  interval_cases i
  · right
    exact Set.empty_subset U
  · left
    exact Set.empty_subset V

/-!
# On paper
The chain $U, \varnothing, V$ works: $\varnothing \subseteq U$ (a step related in the backward direction) and $\varnothing \subseteq V$ (forward). So $U \sim_R V$.
-/
