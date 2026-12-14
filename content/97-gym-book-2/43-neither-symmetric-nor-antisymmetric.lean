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
id: gym-book-2.neither-symmetric-nor-antisymmetric
title: Neither symmetric nor antisymmetric
difficulty: 1
tags: relations true-false
---
-/

/-- `R` is symmetric: if `x` is related to `y`, then `y` is related to `x`. -/
def IsSymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x

/-- `R` is antisymmetric: if `x` and `y` are related both ways, then `x = y`. -/
def IsAntisymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x → x = y

/-- True or false: every relation that is not symmetric is antisymmetric. False. (Book, Exercise 5.E.17) -/
theorem gym_book2_neither_symmetric_nor_antisymmetric :
    ¬ ∀ (X : Type) (R : X → X → Prop), ¬ IsSymmetric R → IsAntisymmetric R := by
  hint (hidden := true) "Try $x \\mathrel{R} y \\iff x \\le y + 1$ on $\\mathbb{N}$: $0 \\mathrel{R} 2$ but not $2 \\mathrel{R} 0$, while $0 \\mathrel{R} 1$ and $1 \\mathrel{R} 0$."
  hint (hidden := true) "Try `intro h`."
  intro h
  have hns : ¬ IsSymmetric (fun x y : ℕ => x ≤ y + 1) := by
    intro hs
    have h1 := hs 0 2 (by norm_num)
    norm_num at h1
  have h2 := h ℕ (fun x y => x ≤ y + 1) hns 0 1 (by norm_num) (by norm_num)
  norm_num at h2

/-!
# On paper
False. On $\mathbb{N}$ let $x \mathrel{R} y$ mean $x \le y + 1$. It is not symmetric: $0 \le 3$, so $0 \mathrel{R} 2$, but $2 \not\le 1$. It is not antisymmetric either: $0 \le 2$ and $1 \le 1$ give $0 \mathrel{R} 1$ and $1 \mathrel{R} 0$, yet $0 \ne 1$.
-/
