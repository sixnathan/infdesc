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
id: relations.not-symmetric
title: Failing symmetry
disabled_tactics: decide omega simp linarith
---

# Intro

To show a relation is not symmetric, find one counterexample: `R x y` but not `R y x`.

`norm_num` checks numerical facts like `(0 : ℤ) ≤ 1`. `norm_num at h1` simplifies a hypothesis,
and a false one such as `1 ≤ 0` closes the goal.
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- `R` is symmetric: if `x` is related to `y`, then `y` is related to `x`. -/
def IsSymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x

/-- `R` is transitive: if `x` is related to `y` and `y` to `z`, then `x` is related to `z`. -/
def IsTransitive {α : Type*} (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z

/-- The relation $\le$ on $\mathbb{Z}$ is not symmetric. -/
theorem relations_not_symmetric : ¬ IsSymmetric (fun a b : ℤ => a ≤ b) := by
  hint "The goal is a negation. What can you assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Which `x`, `y` have `x ≤ y` but not `y ≤ x`?"
  hint (hidden := true) "`h 0 1` turns a proof of `0 ≤ 1` into `1 ≤ 0`."
  hint (hidden := true) "Try `have h1 : (1 : ℤ) ≤ 0 := h 0 1 (by norm_num)`."
  have h1 : (1 : ℤ) ≤ 0 := h 0 1 (by norm_num)
  hint "`h1` is false."
  hint (hidden := true) "Try `norm_num at h1`."
  norm_num at h1

/-!
# On paper
Suppose $\le$ were symmetric. Since $0 \le 1$, we would get $1 \le 0$, which is false. So $\le$ on $\mathbb{Z}$ is not symmetric.
-/
