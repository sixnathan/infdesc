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
id: injections.surjective
title: Surjective functions
new_definitions: Function.Surjective
blocked_theorems: add_right_surjective AddAction.surjective_vadd
---

# Intro

A function `f : X → Y` is *surjective* when every element of the codomain is an output:

    Function.Surjective f  means  ∀ y, ∃ x, f x = y
-/

/-- The function $x \mapsto x - 7$ on $\mathbb{Z}$ is surjective. -/
theorem injections_surjective : Function.Surjective (fun x : ℤ ↦ x - 7) := by
  hint "The definition starts with `∀ y`."
  hint (hidden := true) "Try `intro y`."
  intro y
  hint "Which input does the function send to `y`? Work it out on scrap paper."
  hint (hidden := true) "Solve `x - 7 = y` for `x`, then `use` your answer."
  hint (hidden := true) "Try `use y + 7`."
  use y + 7
  hint "Check that your input works."
  hint (hidden := true) "Plug in with `dsimp`, then `ring`."
  dsimp
  ring

/-!
# Conclusion

The scrap-paper work (solving for `x`) doesn't appear in the proof: only the answer and the check.
-/
