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
id: injections.not-injective
title: A function that isn't injective
---

# Intro

To show `f` is *not* injective, the book says: find two different inputs with the same output.
Squaring sends `1` and `-1` to the same place.

In Lean, assume `h : Function.Injective f` and derive `False`. Feeding `h` a proof of
`f 1 = f (-1)` gives `1 = -1`.
-/

/-- The function $x \mapsto x^2$ on $\mathbb{Z}$ is not injective. -/
theorem injections_not_injective : ¬ Function.Injective (fun x : ℤ ↦ x ^ 2) := by
  hint "Assume it is injective: `intro h`."
  intro h
  hint "Apply `h` to the equation `(fun x : ℤ ↦ x ^ 2) 1 = (fun x : ℤ ↦ x ^ 2) (-1)`, which
    `norm_num` can check:
    `have h1 : (1 : ℤ) = -1 := h (by norm_num)`."
  have h1 : (1 : ℤ) = -1 := h (by norm_num)
  hint (hidden := true) "`h1` is false. `norm_num at h1` (or `linarith`)."
  norm_num at h1

/-!
# Conclusion

A single counterexample is enough to refute a "for all" statement.
-/
