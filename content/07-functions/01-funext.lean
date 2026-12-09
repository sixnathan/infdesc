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
id: functions.funext
title: Function equality
new_tactics: funext
---

# Intro

Two functions `f g : X → Y` are equal when they give the same output on every input:

> To prove `f = g`, take an arbitrary `x` and show `f x = g x`.

The tactic `funext x` does exactly this. (It's the function version of `ext` for sets.)

Here are two different-looking rules for the same function `ℤ → ℤ`.
-/

/-- The functions $x \mapsto (x+1)^2$ and $x \mapsto x^2 + 2x + 1$ on $\mathbb{Z}$ are equal. -/
theorem functions_funext : (fun x : ℤ ↦ (x + 1) ^ 2) = (fun x ↦ x ^ 2 + 2 * x + 1) := by
  hint "Compare the functions at an arbitrary input: `funext x`."
  funext x
  hint "Now it's an identity of integers. `ring` proves it."
  ring

/-!
# Conclusion

A function is determined by its values, not by the formula used to describe it.
-/
