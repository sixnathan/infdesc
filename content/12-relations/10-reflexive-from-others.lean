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
goal_form: intro hs ht h
---

# Intro

Do symmetry and transitivity imply reflexivity? The tempting proof has a gap: it needs every `x`
to be related to *something*. With that extra hypothesis, it goes through.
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
theorem relations_reflexive_from_others {X : Type*} (R : X → X → Prop) :
    IsSymmetric R → IsTransitive R → (∀ x, ∃ y, R x y) → IsReflexive R := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hs ht h`."
  intro hs ht h
  hint "Take an arbitrary `x`."
  hint (hidden := true) "Try `intro x`."
  intro x
  hint "Which hypothesis tells you something about `x`?"
  hint (hidden := true) "`h x` gives a partner `y` with `R x y`."
  hint (hidden := true) "Try `obtain ⟨y, hxy⟩ := h x`."
  obtain ⟨y, hxy⟩ := h x
  hint "How can you get from `x` back to `x`?"
  hint (hidden := true) "Go to `y` and back with `ht`. `hs` gives `R y x`."
  hint (hidden := true) "Try `exact ht x y x hxy (hs x y hxy)`."
  exact ht x y x hxy (hs x y hxy)

/-!
# Conclusion

The empty relation on a nonempty set is symmetric and transitive but not reflexive, so the extra hypothesis is needed.

# On paper
Let $x \in X$. By hypothesis there is some $y$ with $x \,R\, y$. By symmetry, $y \,R\, x$. By transitivity, from $x \,R\, y$ and $y \,R\, x$ we get $x \,R\, x$. Hence $R$ is reflexive.
-/
