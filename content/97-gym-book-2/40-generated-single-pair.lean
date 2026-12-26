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
id: gym-book-2.generated-single-pair
title: Generating from a single pair
difficulty: 3
tags: relations equivalence-relations
needs: equivalence-relations induction functions
goal_form: intro hab x y
---

# Intro

$x \sim_R y$ if there is a chain $x = a_0, a_1, \dots, a_k = y$ where each step $a_i, a_{i+1}$ is related by $R$ one way or the other.
-/

/-- `Gen R x y`: a chain `a 0 = x, …, a k = y` whose consecutive terms are related by `R` in some direction. -/
def Gen {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ k : ℕ, ∃ a : ℕ → X, a 0 = x ∧ a k = y ∧ ∀ i < k, R (a i) (a (i + 1)) ∨ R (a (i + 1)) (a i)

/-- Fix distinct $a, b \in X$ and let $R$ relate $a$ to $b$ only. Then $x \sim_R y$ if and only if $x = y$ or $\{x, y\} = \{a, b\}$, that is, $x = y$, or $x = a$ and $y = b$, or $x = b$ and $y = a$. (Book, Exercise 5.E.9) -/
theorem gym_book2_generated_single_pair {X : Type*} (a b : X) :
    a ≠ b → ∀ (x y : X), (Gen (fun u v => u = a ∧ v = b) x y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  hint (hidden := true) "Try `intro hab x y`."
  intro hab x y
  hint (hidden := true) "For $\\Rightarrow$, show by induction that every term $c_j$ of the chain satisfies $c_j = x$, or $x = a, c_j = b$, or $x = b, c_j = a$."
  hint (hidden := true) "For $\\Leftarrow$, chains of length $0$ and $1$ are enough."
  hint (hidden := true) "Try `constructor`, then `rintro ⟨k, c, rfl, rfl, hs⟩` and `have h : ∀ j ≤ k, c j = c 0 ∨ (c 0 = a ∧ c j = b) ∨ (c 0 = b ∧ c j = a)`."
  constructor
  · rintro ⟨k, c, rfl, rfl, hs⟩
    have h : ∀ j ≤ k, c j = c 0 ∨ (c 0 = a ∧ c j = b) ∨ (c 0 = b ∧ c j = a) := by
      intro j
      induction j with
      | zero => intro _; left; rfl
      | succ j ih =>
        intro hj
        rcases hs j (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases ih (by omega) with h | ⟨h3, h4⟩ | ⟨h3, h4⟩
          · right; left; exact ⟨h.symm.trans h1, h2⟩
          · exact absurd (h1.symm.trans h4) hab
          · left; exact h2.trans h3.symm
        · rcases ih (by omega) with h | ⟨h3, h4⟩ | ⟨h3, h4⟩
          · right; right; exact ⟨h.symm.trans h2, h1⟩
          · left; exact h1.trans h3.symm
          · exact absurd (h4.symm.trans h2) hab
    rcases h k le_rfl with h | h | h
    · left; exact h.symm
    · right; left; exact h
    · right; right; exact h
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · use 0
      use fun _ => x
      refine ⟨rfl, rfl, ?_⟩
      intro i hi
      omega
    · refine ⟨1, fun i => if i = 0 then x else y, rfl, rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      obtain rfl := hi0
      left
      exact ⟨rfl, rfl⟩
    · refine ⟨1, fun i => if i = 0 then x else y, rfl, rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      obtain rfl := hi0
      right
      exact ⟨rfl, rfl⟩

/-!
# On paper
($\Leftarrow$) If $x = y$, the chain $(x)$ works. If $x = a, y = b$, the chain $a, b$ works, and if $x = b, y = a$, the chain $b, a$ works (its step is related backwards).

($\Rightarrow$) Let $c_0 = x, \dots, c_k = y$ be a chain. We show by induction that each $c_j$ is $x$, or $x = a$ and $c_j = b$, or $x = b$ and $c_j = a$. The step from $c_j$ to $c_{j+1}$ is either $c_j = a, c_{j+1} = b$ or $c_j = b, c_{j+1} = a$. If $c_j = x$ this gives the second or third case. If $x = a$ and $c_j = b$, the first kind of step is impossible ($b \ne a$) and the second gives $c_{j+1} = a = x$. Symmetrically if $x = b$ and $c_j = a$. Taking $j = k$: $x = y$, or $x = a$ and $y = b$, or $x = b$ and $y = a$.
-/
