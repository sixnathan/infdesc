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
id: gym-book-1.bijective-composite-example
title: "A bijective composite of non-bijections"
difficulty: 2
tags: bijective injective surjective counterexample
disabled_tactics: decide
needs: injections
---

# Intro

`Unit` has one element `()`, and `Bool` has two, `true` and `false`.
-/

/-- There are $f : X \to Y$ and $g : Y \to Z$ with $g \circ f$ bijective, $f$ not surjective and $g$ not injective. (Book, Exercise 3.E.24(b)) -/
theorem book1_bijective_composite_example : ∃ (f : Unit → Bool) (g : Bool → Unit),
    Function.Bijective (g ∘ f) ∧ ¬ Function.Surjective f ∧ ¬ Function.Injective g := by
  hint (hidden := true) "Let $X = Z$ have one element and $Y$ two. Then $f$ misses a point and $g$ identifies two."
  hint (hidden := true) "`Bool.noConfusion` refutes `true = false`."
  hint (hidden := true) "Try `refine ⟨fun _ ↦ true, fun _ ↦ (), ⟨fun a b _ ↦ rfl, fun c ↦ ⟨(), rfl⟩⟩, ?_, ?_⟩`."
  refine ⟨fun _ ↦ true, fun _ ↦ (), ⟨fun a b _ ↦ rfl, fun c ↦ ⟨(), rfl⟩⟩, ?_, ?_⟩
  · intro h
    obtain ⟨u, hu⟩ := h false
    exact Bool.noConfusion hu
  · intro h
    exact Bool.noConfusion (@h true false rfl)

/-!
# On paper
Let $X = Z = \{\star\}$ and $Y = \{0, 1\}$, with $f(\star) = 1$ and $g(0) = g(1) = \star$. Then $g \circ f : \{\star\} \to \{\star\}$ is the identity, a bijection. But $0$ is not a value of $f$, so $f$ is not surjective, and $g(0) = g(1)$ with $0 \ne 1$, so $g$ is not injective. (By part (a), $f$ must be injective and $g$ surjective.)
-/
