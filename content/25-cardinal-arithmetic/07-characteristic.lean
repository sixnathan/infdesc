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
id: cardinal-arithmetic.characteristic
title: Subsets and characteristic functions
disabled_tactics: simp norm_num ring
new_theorems: Cardinal.mk_bool
---

# Intro

A subset `S ⊆ α` is the same information as its *characteristic function* `α → Bool`, which
answers "is `a ∈ S`?" with `true` or `false`. So `Set α` and `α → Bool` should have the same
cardinality.

Using cardinal arithmetic: `#(Set α) = 2 ^ #α` (`Cardinal.mk_set`), the type `Bool` has two
elements (`Cardinal.mk_bool : #Bool = 2`), and `#Bool ^ #α = #(α → Bool)` by
`Cardinal.power_def`.
-/

open Cardinal

/-- $|\mathcal{P}(\alpha)| = |\{\mathrm{true}, \mathrm{false}\}^\alpha|$. -/
theorem cardinal_arithmetic_characteristic {α : Type} : #(Set α) = #(α → Bool) := by
  hint "Start with `rw [Cardinal.mk_set]`."
  rw [Cardinal.mk_set]
  hint "Now turn the `2` into `#Bool`. That is `Cardinal.mk_bool` used backwards:
    `rw [← Cardinal.mk_bool]`."
  rw [← Cardinal.mk_bool]
  hint (hidden := true) "Finally `rw [Cardinal.power_def]`."
  rw [Cardinal.power_def]

/-!
# Conclusion

This is why the cardinality of the power set is written `2 ^ #α`.
-/
