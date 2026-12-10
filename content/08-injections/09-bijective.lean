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
id: injections.bijective
title: Bijections
new_definitions: Function.Bijective
---

# Intro

A *bijection* is a function that is both injective and surjective:

    Function.Bijective f  means  Function.Injective f ∧ Function.Surjective f
-/

/-- The function $x \mapsto 3 - x$ on $\mathbb{Z}$ is a bijection. -/
theorem injections_bijective : Function.Bijective (fun x : ℤ ↦ 3 - x) := by
  hint "A bijection is two properties at once."
  hint (hidden := true) "Split the goal into injective and surjective."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Injective: proceed as in the first level of this world."
    hint (hidden := true) "Take `a` and `b` with the same output, plug in, and solve."
    hint (hidden := true) "Try `intro a b h`, `dsimp at h`, then `linarith`."
    intro a b h
    dsimp at h
    linarith
  · hint "Surjective: take an arbitrary `y`."
    hint (hidden := true) "Try `intro y`."
    intro y
    hint "Which input does the function send to `y`?"
    hint (hidden := true) "Solve `3 - x = y` for `x`."
    hint (hidden := true) "Try `use 3 - y`, then `dsimp` and `ring`."
    use 3 - y
    dsimp
    ring

/-!
# Conclusion

Bijections pair up the elements of the domain and codomain perfectly, which is why they're used
to compare sizes of sets later on.
-/
