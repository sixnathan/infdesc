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
id: relations.not-transitive
title: Failing transitivity
disabled_tactics: decide omega simp
---

# Intro

`≠` is not transitive: `0 ≠ 1` and `1 ≠ 0`, but `0 ≠ 0` is false.

Assume `h : IsTransitive R`. Then `h 0 1 0 h01 h10` proves `0 ≠ 0`, and a proof of `0 ≠ 0`
applied to `rfl : 0 = 0` gives `False`.
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- `R` is symmetric: if `x` is related to `y`, then `y` is related to `x`. -/
def IsSymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x

/-- `R` is transitive: if `x` is related to `y` and `y` to `z`, then `x` is related to `z`. -/
def IsTransitive {α : Type*} (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z

/-- The relation $\neq$ on $\mathbb{Z}$ is not transitive. -/
theorem relations_not_transitive : ¬ IsTransitive (fun a b : ℤ => a ≠ b) := by
  hint "Assume `h : IsTransitive _` with `intro h`."
  intro h
  hint "Chain `0 ≠ 1` and `1 ≠ 0` with `h`, then apply the result to `rfl`. Each of
    `(0 : ℤ) ≠ 1` and `(1 : ℤ) ≠ 0` can be proved `by norm_num`."
  hint (hidden := true) "`exact h 0 1 0 (by norm_num) (by norm_num) rfl`"
  exact h 0 1 0 (by norm_num) (by norm_num) rfl

/-!
# Conclusion

The counterexample went out and came back: `x = z = 0`. The same out-and-back trick appears
again soon, this time in a proof rather than a counterexample.
-/
