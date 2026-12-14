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
id: gym-book-2.reflexive-not-symmetric
title: Reflexive but not symmetric
difficulty: 1
tags: relations true-false
---
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- `R` is symmetric: if `x` is related to `y`, then `y` is related to `x`. -/
def IsSymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x

/-- True or false: every reflexive relation is symmetric. False. (Book, Exercise 5.E.15) -/
theorem gym_book2_reflexive_not_symmetric :
    ¬ ∀ (X : Type) (R : X → X → Prop), IsReflexive R → IsSymmetric R := by
  hint (hidden := true) "$\\le$ on $\\mathbb{N}$ is reflexive: $0 \\le 1$ but not $1 \\le 0$."
  hint (hidden := true) "Try `intro h` and then `have h1 := h ℕ (fun x y => x ≤ y) (fun x => le_refl x) 0 1 (by norm_num)`."
  intro h
  have h1 := h ℕ (fun x y => x ≤ y) (fun x => le_refl x) 0 1 (by norm_num)
  norm_num at h1

/-!
# On paper
False. The relation $\le$ on $\mathbb{N}$ is reflexive, since $x \le x$ for all $x$. But $0 \le 1$ while $1 \not\le 0$, so it is not symmetric.
-/
