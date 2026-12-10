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
id: relations.symmetric
title: Symmetry
new_definitions: IsSymmetric
new_theorems: add_comm
disabled_tactics: decide omega simp
---

# Intro

A relation is **symmetric** if it works both ways:

    IsSymmetric R  :=  ∀ x y, R x y → R y x

Equality and "is a sibling of" are symmetric; `≤` and `∣` are not.

Consider the relation "`a + b` is even" on `ℤ`, written `2 ∣ a + b`.

New in your inventory: `add_comm x y : x + y = y + x`.
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- `R` is symmetric: if `x` is related to `y`, then `y` is related to `x`. -/
def IsSymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x

/-- The relation $a \sim b \iff 2 \mid a + b$ on $\mathbb{Z}$ is symmetric. -/
theorem relations_symmetric : IsSymmetric (fun a b : ℤ => 2 ∣ a + b) := by
  hint "Unfold what symmetry asks for."
  hint (hidden := true) "Try `intro a b h`."
  intro a b h
  hint "The goal is `2 ∣ b + a` and `h : 2 ∣ a + b`. How do they differ?"
  hint (hidden := true) "Swap the sum in the goal using `add_comm`."
  hint (hidden := true) "Try `rw [add_comm]`."
  rw [add_comm]
  hint "The goal now matches a hypothesis."
  hint (hidden := true) "Try `exact h`."
  exact h

/-!
# Conclusion

Symmetry means you can swap the roles of `x` and `y`. Its graph, drawn as a set of points
`(x, y)`, is symmetric about the diagonal line `y = x`.
-/
