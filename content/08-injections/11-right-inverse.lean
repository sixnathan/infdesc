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
id: injections.right-inverse
title: Right inverses
new_theorems: Function.RightInverse.surjective
disabled_theorems: Function.RightInverse.surjective
new_definitions: Function.RightInverse
blocked_theorems: Function.LeftInverse.surjective Function.HasRightInverse.surjective
---

# Intro

A function `g : Y → X` is a *right inverse* of `f : X → Y` when `f (g y) = y` for every `y`:
`f ∘ g = id`. In Lean:

    Function.RightInverse g f  means  ∀ y, f (g y) = y

(Careful: Lean's argument order puts `g` first in both `LeftInverse g f` and
`RightInverse g f`.)
-/

/-- If $f$ has a right inverse, then $f$ is surjective. -/
theorem injections_right_inverse {X Y : Type} (f : X → Y) (g : Y → X)
    (hg : Function.RightInverse g f) : Function.Surjective f := by
  hint "Take an arbitrary `y`."
  hint (hidden := true) "Try `intro y`."
  intro y
  hint "Which input does `g` suggest?"
  hint (hidden := true) "`hg y : f (g y) = y`."
  hint (hidden := true) "Try `use g y`, then `exact hg y`."
  use g y
  exact hg y

/-!
# Conclusion

The library calls this `Function.RightInverse.surjective`. The converse, that every surjection has
a right inverse, is next, and it needs a new principle.
-/
