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
id: relations.boss
title: "Boss: a close call"
---

# Intro

Consider the relation "`a` is at most one more than `b`" on `ℤ`: `a ≤ b + 1`. Which
properties does it have? Prove that it is reflexive, but neither symmetric nor transitive.

Tips:
* `constructor` splits `A ∧ B ∧ C` into `A` and `B ∧ C`; use it twice.
* `linarith` (from the Numbers world) proves linear inequalities, and `norm_num` checks
  numerical facts, and `norm_num at h` turns a false hypothesis into a finished proof.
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

/-- The relation $a \le b + 1$ on $\mathbb{Z}$ is reflexive, not symmetric, and not transitive. -/
theorem relations_boss :
    IsReflexive (fun a b : ℤ => a ≤ b + 1) ∧ ¬ IsSymmetric (fun a b : ℤ => a ≤ b + 1) ∧
      ¬ IsTransitive (fun a b : ℤ => a ≤ b + 1) := by
  hint "Split off the first part with `constructor`."
  constructor
  · hint "Reflexive: `intro a`, then the goal is `a ≤ a + 1`."
    intro a
    hint (hidden := true) "`linarith`"
    linarith
  constructor
  · hint "Not symmetric: find `a ≤ b + 1` with `b > a + 1`. For instance `a = 0`, `b = 5`."
    intro h
    hint (hidden := true) "`have h1 : (5 : ℤ) ≤ 0 + 1 := h 0 5 (by norm_num)` and then
      `norm_num at h1`."
    have h1 : (5 : ℤ) ≤ 0 + 1 := h 0 5 (by norm_num)
    norm_num at h1
  · hint "Not transitive: step down by one twice. `2 ≤ 1 + 1` and `1 ≤ 0 + 1`, but not
      `2 ≤ 0 + 1`."
    intro h
    hint (hidden := true) "`have h1 : (2 : ℤ) ≤ 0 + 1 := h 2 1 0 (by norm_num) (by norm_num)`
      and then `norm_num at h1`."
    have h1 : (2 : ℤ) ≤ 0 + 1 := h 2 1 0 (by norm_num) (by norm_num)
    norm_num at h1

/-!
# Conclusion

Being "close" is a typical non-transitive relation: small differences add up. Next, the
relations that have all three good properties, reflexive, symmetric and transitive: the
**equivalence relations**.
-/
