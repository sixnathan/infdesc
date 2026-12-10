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
id: injections.left-inverse
title: Left inverses
new_theorems: Function.LeftInverse.injective
disabled_theorems: Function.LeftInverse.injective
new_definitions: Function.LeftInverse
blocked_theorems: Function.RightInverse.injective Function.HasLeftInverse.injective
---

# Intro

A function `g : Y → X` is a *left inverse* of `f : X → Y` when `g` undoes `f`: `g (f x) = x`
for every `x`. In Lean:

    Function.LeftInverse g f  means  ∀ x, g (f x) = x

A function with a left inverse can't lose information, so it is injective.
-/

/-- If $f$ has a left inverse, then $f$ is injective. -/
theorem injections_left_inverse {X Y : Type} (f : X → Y) (g : Y → X)
    (hg : Function.LeftInverse g f) : Function.Injective f := by
  hint "Unfold what injectivity asks for."
  hint (hidden := true) "Try `intro a b h`."
  intro a b h
  hint "How can you get from `a` to `b`, passing through `g`?"
  hint (hidden := true) "Follow the chain `a = g (f a) = g (f b) = b`. A chain of equations is
    a job for `calc`."
  hint (hidden := true) "Try:

    calc a = g (f a) := (hg a).symm
      _ = g (f b) := by rw [h]
      _ = b := hg b

  Alternatively: `rw [← hg a, ← hg b, h]`."
  calc a = g (f a) := (hg a).symm
    _ = g (f b) := by rw [h]
    _ = b := hg b

/-!
# Conclusion

`hg a : g (f a) = a`, and `.symm` flips an equation. The library calls this result
`Function.LeftInverse.injective`.
-/
