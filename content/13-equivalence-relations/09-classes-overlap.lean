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
id: equivalence-relations.classes-overlap
title: Overlapping classes coincide
goal_form: intro hR a b h
---

# Intro

Equivalence classes never partly overlap: two classes are either equal or disjoint.
-/

/-- The equivalence class of `a`: all elements related to `a`. -/
def cls {α : Type*} (R : α → α → Prop) (a : α) : Set α := {x | R x a}

lemma cls_eq_of_rel {α : Type*} (R : α → α → Prop) (hR : Equivalence R) (a b : α)
    (h : R a b) : cls R a = cls R b := by
  ext x
  constructor
  · intro hx
    exact hR.trans hx h
  · intro hx
    exact hR.trans hx (hR.symm h)

/-- If two equivalence classes have a common element, they are equal. -/
theorem eqrel_classes_overlap {X : Type*} (R : X → X → Prop) :
    Equivalence R → ∀ (a b : X), (∃ x, x ∈ cls R a ∧ x ∈ cls R b) → cls R a = cls R b := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hR a b h`."
  intro hR a b h
  hint "Unpack the common element."
  hint (hidden := true) "Try `obtain ⟨x, hxa, hxb⟩ := h`."
  obtain ⟨x, hxa, hxb⟩ := h
  hint "Which result reduces equal classes to `R a b`?"
  hint (hidden := true) "By `cls_eq_of_rel`, it's enough to show `R a b`."
  hint (hidden := true) "Try `apply cls_eq_of_rel R hR`."
  apply cls_eq_of_rel R hR
  hint "How do you get from `a` to `b` by way of `x`?"
  hint (hidden := true) "Symmetry takes `a` to `x`, transitivity on to `b`."
  hint (hidden := true) "Try `exact hR.trans (hR.symm hxa) hxb`."
  exact hR.trans (hR.symm hxa) hxb

/-!
# Conclusion

Every element lies in its own class, and different classes don't overlap. So the classes form a
*partition*: nonempty pieces that cover the set without overlapping.

# On paper
Suppose $x \in [a] \cap [b]$, so $x \sim a$ and $x \sim b$. Since related elements have equal classes, it is enough to show $a \sim b$. By symmetry $a \sim x$, and together with $x \sim b$, transitivity gives $a \sim b$. Therefore $[a] = [b]$.
-/
