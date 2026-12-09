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
id: injections.boss
title: "Boss: bijections are invertible"
blocked_theorems: Function.bijective_iff_has_inverse
---

# Intro

The final result of the chapter: a function is a bijection exactly when it has a two-sided
inverse, a single `g` that is both a left and a right inverse.

For the forward direction, choose a right inverse from surjectivity, then use injectivity to show
it's also a left inverse. The backward direction uses two results from this world.
-/

/-- $f$ is bijective if and only if it has an inverse $g$ with $g \circ f = \mathrm{id}$ and $f \circ g = \mathrm{id}$. -/
theorem injections_boss {X Y : Type} (f : X → Y) :
    Function.Bijective f ↔ ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f := by
  hint "Two directions: `constructor`."
  constructor
  · hint "Take apart the bijection: `rintro ⟨hi, hs⟩`."
    rintro ⟨hi, hs⟩
    hint "Get a right inverse from surjectivity: `choose g hg using hs`."
    choose g hg using hs
    use g
    constructor
    · hint "Left inverse: take `x` and show `g (f x) = x`. Since `f` is injective, it's enough
        to show `f (g (f x)) = f x`."
      hint (hidden := true) "`intro x`, `apply hi`, then `exact hg (f x)`."
      intro x
      apply hi
      exact hg (f x)
    · hint (hidden := true) "`exact hg`."
      exact hg
  · hint "Take the inverse apart: `rintro ⟨g, hl, hr⟩`, then prove injectivity and surjectivity
      using `Function.LeftInverse.injective` and `Function.RightInverse.surjective`."
    rintro ⟨g, hl, hr⟩
    hint (hidden := true) "`exact ⟨hl.injective, hr.surjective⟩`."
    exact ⟨hl.injective, hr.surjective⟩

/-!
# Conclusion

Congratulations, you've finished the chapter on functions! A bijection `f` has a unique inverse,
written `f⁻¹`, and bijections are how mathematicians say two sets "have the same size", which is
where the worlds on finite and infinite sets begin.
-/
