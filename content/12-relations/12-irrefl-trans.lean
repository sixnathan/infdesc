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
id: relations.irrefl-trans
title: Strict orders are antisymmetric
---

# Intro

A relation that is irreflexive and transitive is called a **strict order** (like `<`). It is
automatically antisymmetric, for a rather cheeky reason: `R x y` and `R y x` never hold
together, because transitivity would give `R x x`. So the conclusion `x = y` follows
*vacuously*, from a contradiction.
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

/-- An irreflexive transitive relation is antisymmetric. -/
theorem relations_irrefl_trans {X : Type*} (R : X → X → Prop) (hi : IsIrreflexive R)
    (ht : IsTransitive R) : IsAntisymmetric R := by
  hint "Introduce `x`, `y` and both hypotheses."
  intro x y hxy hyx
  hint "The situation is impossible. Switch to proving `False` with `exfalso`."
  exfalso
  hint "`ht x y x hxy hyx : R x x`, which `hi x` refutes."
  hint (hidden := true) "`exact hi x (ht x y x hxy hyx)`"
  exact hi x (ht x y x hxy hyx)

/-!
# Conclusion

Mathematicians call a relation where `R x y` and `R y x` never both hold **asymmetric**, and
asymmetric relations are always antisymmetric.
-/
