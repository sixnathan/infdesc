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
id: finite-sets.fin
title: The standard finite sets
new_definitions: Fin Fintype.card
new_theorems: Fintype.card_fin
disabled_tactics: simp norm_num
---

# Intro

The book measures a finite set by comparing it with the standard set `[n] = {1, 2, …, n}`. Lean
uses `Fin n`, the type of natural numbers `i` with `i < n`, i.e. `{0, 1, …, n - 1}`. It has `n`
elements: same idea, counted from zero.

When a whole *type* `α` is finite, `Fintype.card α` is its number of elements. The theorem

    Fintype.card_fin (n : ℕ) : Fintype.card (Fin n) = n

says that `Fin n` really has `n` elements.
-/

/-- The standard set with $n$ elements has $n$ elements. -/
theorem finite_sets_fin (n : ℕ) : Fintype.card (Fin n) = n := by
  hint "Is there a theorem in your inventory that says exactly this?"
  hint (hidden := true) "It's `Fintype.card_fin`, applied to `n`."
  hint (hidden := true) "Try `exact Fintype.card_fin n` (or `rw [Fintype.card_fin]`)."
  exact Fintype.card_fin n

/-!
# Conclusion

`Fin n` is our yardstick: to say "`α` has `n` elements" we will compare `α` with `Fin n`.
-/
