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
id: gym-book-2.generated-of-equivalence
title: Generating from an equivalence
difficulty: 2
tags: relations equivalence-relations
---

# Intro

$x \sim_R y$ if there is a chain $x = a_0, a_1, \dots, a_k = y$ where each step $a_i, a_{i+1}$ is related by $R$ one way or the other.
-/

/-- `Gen R x y`: a chain `a 0 = x, …, a k = y` whose consecutive terms are related by `R` in some direction. -/
def Gen {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ k : ℕ, ∃ a : ℕ → X, a 0 = x ∧ a k = y ∧ ∀ i < k, R (a i) (a (i + 1)) ∨ R (a (i + 1)) (a i)

/-- If $R$ is an equivalence relation, then $\sim_R = R$. (Book, Exercise 5.E.13) -/
theorem gym_book2_generated_of_equivalence {X : Type*} (R : X → X → Prop) (hR : Equivalence R) :
    Gen R = R := by
  hint (hidden := true) "A one-step chain shows $R \\subseteq {\\sim_R}$. For the other direction walk along a chain using symmetry and transitivity of $R$."
  hint (hidden := true) "After `ext x y` and `constructor`, prove `∀ j ≤ k, R (a 0) (a j)` by induction on `j`."
  hint (hidden := true) "Try `ext x y` and then `constructor`."
  ext x y
  constructor
  · rintro ⟨k, a, rfl, rfl, hs⟩
    have h : ∀ j ≤ k, R (a 0) (a j) := by
      intro j
      induction j with
      | zero => intro _; exact hR.refl _
      | succ j ih =>
        intro hj
        have step : R (a j) (a (j + 1)) := by
          rcases hs j (by omega) with h | h
          · exact h
          · exact hR.symm h
        exact hR.trans (ih (by omega)) step
    exact h k le_rfl
  · intro h
    refine ⟨1, fun i => if i = 0 then x else y, rfl, rfl, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    obtain rfl := hi0
    left
    exact h

/-!
# On paper
If $x \mathrel{R} y$, the chain $x, y$ shows $x \sim_R y$. Conversely, let $a_0, \dots, a_k$ be a chain from $x$ to $y$. By induction on $j \le k$, $a_0 \mathrel{R} a_j$: true for $j = 0$ by reflexivity, and each step gives $a_j \mathrel{R} a_{j+1}$ (directly or by symmetry), so transitivity gives $a_0 \mathrel{R} a_{j+1}$. With $j = k$, $x \mathrel{R} y$. So $\sim_R$ and $R$ relate the same pairs.
-/
