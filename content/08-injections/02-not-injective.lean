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

To show `f` is *not* injective, it's enough to find two different inputs with the same output.
-/

/-- The function $x \mapsto x^2$ on $\mathbb{Z}$ is not injective. -/
theorem injections_not_injective : ¬ Function.Injective (fun x : ℤ ↦ x ^ 2) := by
  hint "The goal is a negation. What can you assume?"
  hint (hidden := true) "Assume the function is injective, and derive `False`."
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Which two different integers have the same square?"
  hint (hidden := true) "`1` and `-1` do. Feeding `h` a proof of
    `(fun x : ℤ ↦ x ^ 2) 1 = (fun x : ℤ ↦ x ^ 2) (-1)`, which `norm_num` can check, gives
    `1 = -1`."
  hint (hidden := true) "Try `have h1 : (1 : ℤ) = -1 := h (by norm_num)`."
  have h1 : (1 : ℤ) = -1 := h (by norm_num)
  hint "`h1` is false."
  hint (hidden := true) "Try `norm_num at h1` (or `linarith`)."
  norm_num at h1

/-!
# Conclusion

A single counterexample is enough to refute a "for all" statement.
-/
