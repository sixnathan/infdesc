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
title: "Bijections are invertible"
blocked_theorems: Function.bijective_iff_has_inverse
---

# Intro

The chapter's last result: bijections are exactly the functions with a two-sided inverse.
-/

/-- $f$ is bijective if and only if it has an inverse $g$ with $g \circ f = \mathrm{id}$ and $f \circ g = \mathrm{id}$. -/
theorem injections_bijections_are_invertible {X Y : Type} (f : X → Y) :
    Function.Bijective f ↔ ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f := by
  hint "An `↔` has two directions."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Take apart the bijection."
    hint (hidden := true) "Try `rintro ⟨hi, hs⟩`."
    rintro ⟨hi, hs⟩
    hint "Where can a candidate inverse come from?"
    hint (hidden := true) "Surjectivity gives a right inverse, by choice."
    hint (hidden := true) "Try `choose g hg using hs`."
    choose g hg using hs
    use g
    constructor
    · hint "Left inverse: which hypothesis concludes an equation between inputs?"
      hint (hidden := true) "`f` is injective, so show `f (g (f x)) = f x`."
      hint (hidden := true) "Try `intro x`, `apply hi`, then `exact hg (f x)`."
      intro x
      apply hi
      exact hg (f x)
    · hint "Right inverse: you already have it."
      hint (hidden := true) "Try `exact hg`."
      exact hg
  · hint "Take the inverse apart."
    hint (hidden := true) "Try `rintro ⟨g, hl, hr⟩`."
    rintro ⟨g, hl, hr⟩
    hint "Two results from this world, about inverses, do the work."
    hint (hidden := true) "Dot notation: `hl.injective` and `hr.surjective`."
    hint (hidden := true) "Try `exact ⟨hl.injective, hr.surjective⟩`."
    exact ⟨hl.injective, hr.surjective⟩

/-!
# Conclusion

A bijection `f` has a unique inverse, written `f⁻¹`. Bijections are how mathematicians say two
sets have the same size.

# On paper

($\Rightarrow$) Suppose $f$ is bijective. Since $f$ is surjective, for each $y \in Y$ we may choose $g(y) \in X$ with $f(g(y)) = y$; so $g$ is a right inverse of $f$. For the left inverse, let $x \in X$. Applying the right-inverse property at $f(x)$ gives $f(g(f(x))) = f(x)$, and since $f$ is injective, $g(f(x)) = x$.

($\Leftarrow$) Suppose $g$ is both a left and a right inverse of $f$. A function with a left inverse is injective, and a function with a right inverse is surjective, so $f$ is bijective.
-/
