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
id: relations.irreflexive
title: Irreflexivity
new_definitions: IsIrreflexive
new_theorems: lt_irrefl
disabled_tactics: decide omega simp linarith nlinarith norm_num
---

# Intro

**Definition.** $R$ is *irreflexive* if no element is related to itself:
$\forall x,\ \neg(x \mathrel{R} x)$. In Lean:

```
IsIrreflexive R := ∀ x, ¬ R x x
```

This is stronger than “not reflexive”. `<` is irreflexive: `lt_irrefl a : ¬ a < a`.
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

/-- The relation $<$ on $\mathbb{Z}$ is irreflexive. -/
theorem relations_irreflexive : IsIrreflexive (fun a b : ℤ => a < b) := by
  hint "Unfold what irreflexivity asks for. `¬ P` means `P → False`."
  hint (hidden := true) "Introduce `a` and `h : a < a`."
  hint (hidden := true) "Try `intro a h`."
  intro a h
  hint "Which theorem in your inventory refutes `a < a`?"
  hint (hidden := true) "Try `exact lt_irrefl a h`."
  exact lt_irrefl a h

/-!
# Conclusion

A relation on a nonempty set can be neither: `x * y = 1` on `ℤ` relates `1` to itself but not `2`.

# On paper
Let $a \in \mathbb{Z}$. No number is less than itself, so $a < a$ is false. Hence $<$ is irreflexive.
-/
