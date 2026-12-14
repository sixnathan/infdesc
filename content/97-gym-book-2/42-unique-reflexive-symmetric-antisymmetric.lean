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
id: gym-book-2.unique-reflexive-symmetric-antisymmetric
title: Only equality is all three
difficulty: 2
tags: relations true-false
---
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- `R` is symmetric: if `x` is related to `y`, then `y` is related to `x`. -/
def IsSymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x

/-- `R` is antisymmetric: if `x` and `y` are related both ways, then `x = y`. -/
def IsAntisymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x → x = y

/-- True or false: there is a unique relation on $\mathbb{N}$ that is reflexive, symmetric and antisymmetric. True: it is equality. (Book, Exercise 5.E.16) -/
theorem gym_book2_unique_reflexive_symmetric_antisymmetric :
    ∃! R : ℕ → ℕ → Prop, IsReflexive R ∧ IsSymmetric R ∧ IsAntisymmetric R := by
  hint (hidden := true) "Equality works. For uniqueness: if $x \\mathrel{R} y$ then $y \\mathrel{R} x$ by symmetry, so $x = y$; and $x \\mathrel{R} x$ by reflexivity."
  hint (hidden := true) "Show two relations are equal with `ext x y`."
  hint (hidden := true) "Try `refine ⟨fun x y => x = y, ⟨fun x => rfl, fun x y h => h.symm, fun x y h _ => h⟩, ?_⟩`."
  refine ⟨fun x y => x = y, ⟨fun x => rfl, fun x y h => h.symm, fun x y h _ => h⟩, ?_⟩
  rintro R ⟨hr, hs, ha⟩
  ext x y
  constructor
  · intro h
    exact ha x y h (hs x y h)
  · rintro rfl
    exact hr x

/-!
# On paper
True. Equality is reflexive, symmetric and antisymmetric. Conversely let $R$ have all three properties. If $x \mathrel{R} y$ then $y \mathrel{R} x$ by symmetry, so $x = y$ by antisymmetry; and if $x = y$ then $x \mathrel{R} y$ by reflexivity. So $R$ relates exactly the equal pairs: $R$ is equality.
-/
