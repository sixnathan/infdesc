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
id: relations.symm-antisymm
title: Symmetric and antisymmetric
disabled_tactics: tauto
goal_form: intro hs ha x y h
---

# Intro

Symmetric and antisymmetric sound like opposites, but equality is both. Such a relation only
relates an element to itself.
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- `R` is symmetric: if `x` is related to `y`, then `y` is related to `x`. -/
def IsSymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x

/-- `R` is transitive: if `x` is related to `y` and `y` to `z`, then `x` is related to `z`. -/
def IsTransitive {α : Type*} (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z

/-- `R` is antisymmetric: if `x` and `y` are related both ways, then `x = y`. -/
def IsAntisymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x → x = y

/-- `R` is irreflexive: no `x` is related to itself. -/
def IsIrreflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, ¬ R x x

/-- A relation that is both symmetric and antisymmetric only relates equal elements. -/
theorem relations_symm_antisymm {X : Type*} (R : X → X → Prop) :
    IsSymmetric R → IsAntisymmetric R → ∀ (x y : X), R x y → x = y := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hs ha x y h`."
  intro hs ha x y h
  hint "Which hypothesis can conclude `x = y`?"
  hint (hidden := true) "Antisymmetry also needs `R y x`. Symmetry gives it."
  hint (hidden := true) "Try `exact ha x y h (hs x y h)`."
  exact ha x y h (hs x y h)

/-!
# Conclusion

So the relations that are both are exactly those contained in equality.

# On paper
Suppose $x \,R\, y$. By symmetry, $y \,R\, x$. By antisymmetry, $x \,R\, y$ and $y \,R\, x$ give $x = y$.
-/
