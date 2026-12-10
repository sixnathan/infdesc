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
id: functions.id
title: The identity function
new_theorems: Function.comp_id Function.id_comp
disabled_theorems: Function.comp_id Function.id_comp
new_definitions: id
disabled_tactics: simp
---

# Intro

The *identity function* `id : X → X` sends each `x` to itself: `id x = x`. It does nothing when
you compose with it, on either side.
-/

/-- $f \circ \mathrm{id}_X = f$ and $\mathrm{id}_Y \circ f = f$. -/
theorem functions_id {X Y : Type} (f : X → Y) : f ∘ id = f ∧ id ∘ f = f := by
  hint "How many equations are there?"
  hint (hidden := true) "Two equations: `constructor`."
  constructor
  · hint "Two functions are equal. How do you start?"
    hint (hidden := true) "`funext x`."
    funext x
    hint "What is each side, by definition?"
    hint (hidden := true) "Both sides are `f x` by definition: `rfl`."
    rfl
  · hint "Just like the first equation."
    hint (hidden := true) "`funext x` then `rfl`."
    funext x
    rfl

/-!
# Conclusion

These are `Function.comp_id` and `Function.id_comp`.
-/
