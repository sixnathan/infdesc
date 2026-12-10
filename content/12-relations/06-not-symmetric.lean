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

To show a relation is **not** symmetric, find a counterexample: a pair with `R x y` but not
`R y x`.

`norm_num` (from the Numbers world) checks numerical facts like `(0 : ℤ) ≤ 1`, and
`norm_num at h1` simplifies a hypothesis; a false hypothesis such as `1 ≤ 0` becomes `False`
and closes the goal.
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
  hint "Find `x` and `y` with `x ≤ y` but not `y ≤ x`, and feed them to `h`."
  hint (hidden := true) "`0 ≤ 1` but not `1 ≤ 0`. `h 0 1` turns a proof of `0 ≤ 1` into a
    proof of `1 ≤ 0`."
  hint (hidden := true) "Try `have h1 : (1 : ℤ) ≤ 0 := h 0 1 (by norm_num)`."
  have h1 : (1 : ℤ) ≤ 0 := h 0 1 (by norm_num)
  hint "`h1` is false."
  hint (hidden := true) "Try `norm_num at h1`."
  norm_num at h1

/-!
# Conclusion

One counterexample is enough to refute a "for all" statement. A relation can also be
neither symmetric nor antisymmetric, so failing one property tells you nothing about the
other.
-/
