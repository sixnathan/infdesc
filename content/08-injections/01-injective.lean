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
id: injections.injective
title: Injective functions
new_definitions: Function.Injective
---

# Intro

A function `f : X → Y` is *injective* when different inputs give different outputs. It's easier
to work with the contrapositive form, which is how Lean defines it:

    Function.Injective f  means  ∀ a b, f a = f b → a = b

The book's strategy: to prove `f` injective, take `a` and `b` with `f a = f b`, and deduce
`a = b`. In Lean: `intro a b h`.
-/

/-- The function $x \mapsto 2x + 3$ on $\mathbb{Z}$ is injective. -/
theorem injections_injective : Function.Injective (fun x : ℤ ↦ 2 * x + 3) := by
  hint "Take two inputs with the same output: `intro a b h`."
  intro a b h
  hint "`h` still has the `fun`s in it. Plug in the inputs with `dsimp at h`."
  dsimp at h
  hint "Now `h : 2 * a + 3 = 2 * b + 3`. Finish with `linarith` (or `omega`)."
  linarith

/-!
# Conclusion

Algebraically: subtract `3` and divide by `2`. `linarith` did it for you.
-/
