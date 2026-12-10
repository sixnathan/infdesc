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
  hint "The goal is a conjunction of three parts."
  hint (hidden := true) "`constructor` splits `A ∧ B ∧ C` into `A` and `B ∧ C`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Reflexive: unfold the definition."
    hint (hidden := true) "Try `intro a`."
    intro a
    hint "The goal `a ≤ a + 1` is a linear inequality."
    hint (hidden := true) "Try `linarith`."
    linarith
  hint "Two parts left."
  hint (hidden := true) "Try `constructor` again."
  constructor
  · hint "Not symmetric: you need a counterexample."
    hint (hidden := true) "Try `intro h`."
    intro h
    hint "Find `a` and `b` with `a ≤ b + 1` but not `b ≤ a + 1`."
    hint (hidden := true) "For instance `a = 0`, `b = 5`."
    hint (hidden := true) "Try `have h1 : (5 : ℤ) ≤ 0 + 1 := h 0 5 (by norm_num)` and then
      `norm_num at h1`."
    have h1 : (5 : ℤ) ≤ 0 + 1 := h 0 5 (by norm_num)
    norm_num at h1
  · hint "Not transitive: small steps add up."
    hint (hidden := true) "Try `intro h`."
    intro h
    hint "Find `a`, `b`, `c` with `a ≤ b + 1` and `b ≤ c + 1` but not `a ≤ c + 1`."
    hint (hidden := true) "Step down by one twice: `2 ≤ 1 + 1` and `1 ≤ 0 + 1`, but not
      `2 ≤ 0 + 1`."
    hint (hidden := true) "Try `have h1 : (2 : ℤ) ≤ 0 + 1 := h 2 1 0 (by norm_num) (by norm_num)`
      and then `norm_num at h1`."
    have h1 : (2 : ℤ) ≤ 0 + 1 := h 2 1 0 (by norm_num) (by norm_num)
    norm_num at h1

/-!
# Conclusion

Being "close" is a typical non-transitive relation: small differences add up. Next, the
relations that have all three good properties, reflexive, symmetric and transitive: the
**equivalence relations**.
-/
