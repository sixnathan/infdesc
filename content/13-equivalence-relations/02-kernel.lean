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
id: equivalence-relations.kernel
title: Same value, same class
new_definitions: Equivalence
blocked_theorems: Equivalence.of_isEquiv InvImage.equivalence equivalence_iff_isEquiv
---

# Intro

In Lean, `Equivalence R` bundles the three properties:

* `refl : ∀ x, R x x`
* `symm : ∀ {x y}, R x y → R y x`
* `trans : ∀ {x y z}, R x y → R y z → R x z`

The curly braces mean `x`, `y`, `z` are *implicit*: when you **use** `symm` you don't write
them, Lean works them out. When you **prove** `symm`, `intro x y h` still introduces them.
`constructor` splits `Equivalence R` into the three goals.

The most general example: any function `f` gives the equivalence relation "`f x = f y`".
-/

/-- For any function $f$, the relation $f(x) = f(y)$ is an equivalence relation. -/
theorem eqrel_kernel {X Y : Type*} (f : X → Y) : Equivalence (fun x y => f x = f y) := by
  hint "There are three properties to prove."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Reflexivity: anything is equal to itself."
    hint (hidden := true) "Try `intro x`, then `rfl`."
    intro x
    rfl
  · hint "Symmetry: introduce two elements and the hypothesis."
    hint (hidden := true) "Try `intro x y h`."
    intro x y h
    hint "The goal is `h` the wrong way round."
    hint (hidden := true) "Try `exact h.symm`."
    exact h.symm
  · hint "Transitivity: introduce everything."
    hint (hidden := true) "Try `intro x y z h1 h2`."
    intro x y z h1 h2
    hint "The goal is `f x = f z`. Use what you know about `f x` and `f y`."
    hint (hidden := true) "Try `rw [h1, h2]`."
    rw [h1, h2]

/-!
# Conclusion

This is called the **kernel** of `f`. In fact every equivalence relation is the kernel of
some function: the quotient map, which sends each element to its class. You'll meet it at
the end of this world.
-/
