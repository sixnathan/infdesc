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
id: gym-book-1.even-and-odd-function
title: "Both even and odd"
difficulty: 2
tags: functions functional-equations uniqueness
needs: functions
---

# Intro

`EvenFun f` means $f(-x) = f(x)$ for all $x$, and `OddFun f` means $f(-x) = -f(x)$ for all $x$.
-/

/-- `f` is even: `f (-x) = f x` for all `x`. -/
def EvenFun (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = f x

/-- `f` is odd: `f (-x) = -f x` for all `x`. -/
def OddFun (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = -f x

/-- There is a unique function $f : \mathbb{R} \to \mathbb{R}$ that is both even and odd. (Book, Exercise 3.E.6) -/
theorem book1_even_and_odd_function : ∃! f : ℝ → ℝ, EvenFun f ∧ OddFun f := by
  hint (hidden := true) "The zero function. If $f$ is both, $f(x) = f(-x) = -f(x)$, so $f(x) = 0$."
  hint (hidden := true) "Try `refine ⟨fun _ ↦ 0, ⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩, ?_⟩`."
  refine ⟨fun _ ↦ 0, ⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩, ?_⟩
  rintro f ⟨he, ho⟩
  funext x
  have h1 := he x
  have h2 := ho x
  linarith

/-!
# On paper
The zero function is even and odd: $0 = 0$ and $0 = -0$. If $f$ is even and odd, then for every $x$, $f(x) = f(-x) = -f(x)$, so $2f(x) = 0$ and $f(x) = 0$. Hence $f$ is the zero function.
-/
