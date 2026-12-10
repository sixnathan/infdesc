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
id: relations.reflexive
title: Reflexivity
new_definitions: IsReflexive
disabled_tactics: decide omega norm_num simp
blocked_theorems: refl refl_of
---

# Intro

A relation `R` is **reflexive** if every element is related to itself:

    IsReflexive R  :=  ∀ x, R x x

Equality and `≤` are reflexive; `<` and `≠` are not.

To prove `IsReflexive R` you can `intro` an element straight away: Lean unfolds the
definition for you.
-/

/-- `R` is reflexive: every `x` is related to itself. -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x

/-- Divisibility on $\mathbb{Z}$ is reflexive. -/
theorem relations_reflexive : IsReflexive (fun a b : ℤ => a ∣ b) := by
  hint "Reflexivity is a statement about every integer."
  hint (hidden := true) "Try `intro a`."
  intro a
  hint "To show `a ∣ a`, which multiplier works?"
  hint (hidden := true) "`a = a * 1`."
  hint (hidden := true) "Try `use 1`."
  use 1
  hint "The goal is pure algebra."
  hint (hidden := true) "`ring` (from the Numbers world) proves equations that follow from the
    rules of algebra. Try `ring`."
  ring

/-!
# Conclusion

Notice that after `intro a` the goal was `a ∣ a`, not `(fun a b => a ∣ b) a a`: Lean
simplified the function application for you.
-/
