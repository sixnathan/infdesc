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
id: relations.reflexive-from-others
title: Is reflexivity redundant?
---

# Intro

Do symmetry and transitivity together imply reflexivity? A tempting argument says yes, but it
has a gap: it only works if every `x` is related to *something*. Prove that, with this extra
hypothesis, the conclusion does hold.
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

/-- If $R$ is symmetric and transitive, and every $x$ is related to some $y$, then $R$ is
reflexive. -/
theorem relations_reflexive_from_others {X : Type*} (R : X → X → Prop) (hs : IsSymmetric R)
    (ht : IsTransitive R) (h : ∀ x, ∃ y, R x y) : IsReflexive R := by
  hint "Take an arbitrary `x`."
  hint (hidden := true) "Try `intro x`."
  intro x
  hint "Which hypothesis tells you something about `x`?"
  hint (hidden := true) "`h x` gives a partner `y` with `R x y`."
  hint (hidden := true) "Try `obtain ⟨y, hxy⟩ := h x`."
  obtain ⟨y, hxy⟩ := h x
  hint "How can you get from `x` back to `x`?"
  hint (hidden := true) "Go from `x` to `y` and back: `ht x y x` needs `R x y` and `R y x`, and
    `hs` provides the second."
  hint (hidden := true) "Try `exact ht x y x hxy (hs x y hxy)`."
  exact ht x y x hxy (hs x y hxy)

/-!
# Conclusion

The empty relation on a nonempty set is symmetric and transitive but not reflexive, so the
extra hypothesis really is needed.
-/
