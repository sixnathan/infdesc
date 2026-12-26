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
id: relations.every-relation
title: Every relation?
disabled_tactics: decide omega simp
---

# Intro

A hypothesis about every type and every relation applies to particular ones, given as
arguments. From `h : ∀ (X : Type) (R : X → X → Prop), P X R`, the term `h ℤ (fun a b ↦ a ≤ b)`
is the statement `P` for `≤` on `ℤ`. A relation is written with `fun`: `fun a b ↦ a = b` relates
`a` to `b` when they are equal.
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- Not every relation on every type is reflexive. -/
theorem relations_every_relation : ¬ ∀ (X : Type) (R : X → X → Prop), IsReflexive R := by
  hint "The goal is a negation. What can you assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "`h` holds for every type and every relation. Which choice makes it say something false?"
  hint (hidden := true) "On `ℕ`, the relation `fun _ _ ↦ False` relates nothing, not even `0` to `0`."
  hint (hidden := true) "Try `exact h ℕ (fun _ _ ↦ False) 0`."
  exact h ℕ (fun _ _ ↦ False) 0

/-!
# Conclusion

A claim about every type is refuted by one type, one relation on it and one element.

# On paper
Let $R$ be the empty relation on $\mathbb{N}$. Then $0 \mathrel{R} 0$ fails, so $R$ is not reflexive, and not every relation is reflexive.
-/
