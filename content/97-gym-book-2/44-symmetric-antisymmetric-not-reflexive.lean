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
id: gym-book-2.symmetric-antisymmetric-not-reflexive
title: Symmetric and antisymmetric, not reflexive
difficulty: 1
tags: relations true-false
---
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- `R` is symmetric: if `x` is related to `y`, then `y` is related to `x`. -/
def IsSymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x

/-- `R` is antisymmetric: if `x` and `y` are related both ways, then `x = y`. -/
def IsAntisymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x → x = y

/-- True or false: every symmetric, antisymmetric relation is reflexive. False. (Book, Exercise 5.E.18) -/
theorem gym_book2_symmetric_antisymmetric_not_reflexive :
    ¬ ∀ (X : Type) (R : X → X → Prop), IsSymmetric R → IsAntisymmetric R → IsReflexive R := by
  hint (hidden := true) "The empty relation on an inhabited set."
  hint (hidden := true) "Try `intro h` and then `exact h ℕ (fun _ _ => False) (fun _ _ h => h) (fun _ _ h _ => h.elim) 0`."
  intro h
  exact h ℕ (fun _ _ => False) (fun _ _ h => h) (fun _ _ h _ => h.elim) 0

/-!
# On paper
False. The empty relation on $\mathbb{N}$ (relating nothing) is symmetric and antisymmetric, because their hypotheses $x \mathrel{R} y$ never hold. It is not reflexive, since $0 \mathrel{R} 0$ fails.
-/
