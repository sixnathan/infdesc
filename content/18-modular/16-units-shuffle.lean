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
id: modular.units-shuffle
title: Multiplying shuffles the units
new_definitions: Units
new_theorems: Fintype.prod_bijective mul_left_cancel mul_inv_cancel_left
provides: true
---

# Intro

The book proves Euler's theorem with the set `X` of the `φ(n)` classes modulo `n` that are
coprime to `n`. These are exactly the classes with a multiplicative inverse, the **units** of
`ZMod n`. Lean writes this set `(ZMod n)ˣ` (type `ˣ` as `\^x`); its elements can be
multiplied, and every `u` has an inverse `u⁻¹`.

The first step of the proof: if `u` is a unit, multiplying every unit by `u` just shuffles
the units, so the products `∏ x, u * x` and `∏ x, x` over all units are equal.

New: a product can be reindexed along a bijection,

`Fintype.prod_bijective e he f g h : ∏ x, f x = ∏ x, g x`

for a bijection `e` (proof `he`) with `h : ∀ x, f x = g (e x)`. Also new:
`mul_left_cancel : a * b = a * c → b = c` and `mul_inv_cancel_left a b : a * (a⁻¹ * b) = b`.

(`[NeZero n]` says `n ≠ 0`, so that `ZMod n` is finite.)
-/

/-- If $u$ is a unit modulo $n$, then $\prod_x ux = \prod_x x$, the products over all units. -/
theorem prod_units_mul_left (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    ∏ x : (ZMod n)ˣ, u * x = ∏ x : (ZMod n)ˣ, x := by
  hint "Which bijection of the units turns each `x` into `u * x`?"
  hint (hidden := true) "Reindex along `x ↦ u * x` with `Fintype.prod_bijective`."
  hint (hidden := true) "Try `apply Fintype.prod_bijective (fun x => u * x)`."
  apply Fintype.prod_bijective (fun x => u * x)
  · hint "Bijective means injective and surjective: `constructor`."
    constructor
    · hint "Injective: if `u * x = u * y`, why is `x = y`?"
      hint (hidden := true) "`intro x y h`, then cancel `u` in `h` with `mul_left_cancel`."
      hint (hidden := true) "`intro x y h`, then `exact mul_left_cancel h`."
      intro x y h
      exact mul_left_cancel h
    · hint "Surjective: given `y`, which `x` has `u * x = y`?"
      hint (hidden := true) "`intro y`, then `use u⁻¹ * y`."
      intro y
      use u⁻¹ * y
      hint "Cancel `u` against `u⁻¹`."
      hint (hidden := true) "Try `exact mul_inv_cancel_left u y`."
      exact mul_inv_cancel_left u y
  · hint "Check that the factors match."
    hint (hidden := true) "`intro x`, then `rfl`: both sides are `u * x` by definition."
    intro x
    rfl

/-!
# Conclusion

Now in your inventory as `prod_units_mul_left`. For example, the units modulo `8` are
`1, 3, 5, 7`, and multiplying them by `3` gives `3, 1, 7, 5`.
-/
