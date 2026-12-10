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

The type `Bool` has two elements:

    Cardinal.mk_bool : #Bool = 2
-/

open Cardinal

/-- $|\mathcal{P}(\alpha)| = |\{\mathrm{true}, \mathrm{false}\}^\alpha|$. -/
theorem cardinal_arithmetic_characteristic {α : Type} : #(Set α) = #(α → Bool) := by
  hint "Express both sides as powers of cardinals."
  hint (hidden := true) "On the left, `Cardinal.mk_set` gives `2 ^ #α`."
  hint (hidden := true) "`rw [Cardinal.mk_set]`"
  rw [Cardinal.mk_set]
  hint "The right-hand side involves `Bool`, the left-hand side `2`. Make them match."
  hint (hidden := true) "Turn the `2` into `#Bool`: that is `Cardinal.mk_bool` used backwards."
  hint (hidden := true) "`rw [← Cardinal.mk_bool]`"
  rw [← Cardinal.mk_bool]
  hint "A power of cardinals counts functions."
  hint (hidden := true) "Finally `rw [Cardinal.power_def]`."
  rw [Cardinal.power_def]

/-!
# Conclusion

This is why the cardinality of the power set is written `2 ^ #α`.
-/
