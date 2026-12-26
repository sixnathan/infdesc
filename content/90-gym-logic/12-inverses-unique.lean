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
id: gym-logic.inverses-unique
title: Left and right inverses agree
difficulty: 2
tags: functions inverses
needs: functions
goal_form: intro hgf hfh
---
-/

/-- If $g \circ f = \mathrm{id}_X$ and $f \circ h = \mathrm{id}_Y$, then $g = h$. -/
theorem gym_inverses_unique {X Y : Type} (f : X → Y) (g h : Y → X) :
    g ∘ f = id → f ∘ h = id → g = h := by
  hint (hidden := true) "Try `intro hgf hfh`."
  intro hgf hfh
  hint (hidden := true) "Compute $g \\circ f \\circ h$ in two ways, using associativity of composition."
  hint (hidden := true) "Try `calc g = g ∘ id := rfl` and continue with `_ = g ∘ (f ∘ h) := by rw [hfh]`."
  calc g = g ∘ id := rfl
    _ = g ∘ (f ∘ h) := by rw [hfh]
    _ = (g ∘ f) ∘ h := rfl
    _ = id ∘ h := by rw [hgf]
    _ = h := rfl

/-!
# On paper
Composition is associative, so
$$g = g \circ \mathrm{id}_Y = g \circ (f \circ h) = (g \circ f) \circ h = \mathrm{id}_X \circ h = h.$$
In particular, a function with both a left and a right inverse has exactly one two-sided inverse.
-/
