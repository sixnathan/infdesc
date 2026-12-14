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

The book's proof of Euler's theorem uses the *units* of `ZMod n`, the classes with an inverse,
written `(ZMod n)ˣ`. Multiplying all units by one unit `u` only shuffles them. New: reindexing
along a bijection, and two cancellation laws.

```
Fintype.prod_bijective e he f g h : ∏ x, f x = ∏ x, g x
    -- he : Function.Bijective e,  h : ∀ x, f x = g (e x)
mul_left_cancel : a * b = a * c → b = c
mul_inv_cancel_left a b : a * (a⁻¹ * b) = b
```

Type `\^x` for ˣ.

> `[NeZero n]` says `n ≠ 0`, so that `ZMod n` is finite.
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
      hint (hidden := true) "Cancel `u` in `h` with `mul_left_cancel`."
      hint (hidden := true) "Try `intro x y h`, then `exact mul_left_cancel h`."
      intro x y h
      exact mul_left_cancel h
    · hint "Surjective: given `y`, which `x` has `u * x = y`?"
      hint (hidden := true) "Try `intro y`, then `use u⁻¹ * y`."
      intro y
      use u⁻¹ * y
      hint "Cancel `u` against `u⁻¹`."
      hint (hidden := true) "Try `exact mul_inv_cancel_left u y`."
      exact mul_inv_cancel_left u y
  · hint "Check that the factors match."
    hint (hidden := true) "Both are `u * x`. Try `intro x`, then `rfl`."
    intro x
    rfl

/-!
# Conclusion

Now in your inventory as `prod_units_mul_left`. Modulo `8` the units are `1, 3, 5, 7`; times
`3` they become `3, 1, 7, 5`.

# On paper

Let $U$ be the set of units modulo $n$, and define $f : U \to U$ by $f(x) = ux$. It is injective:
if $ux = uy$, multiplying by $u^{-1}$ gives $x = y$. It is surjective: any $y \in U$ equals
$f(u^{-1}y)$. So $f$ is a bijection, and the factors $ux$ for $x \in U$ are the elements of $U$
in another order. Since multiplication is commutative, $\prod_{x \in U} ux = \prod_{x \in U} x$.
-/
