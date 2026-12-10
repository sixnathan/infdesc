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
id: cardinality.cantor
title: Power sets are bigger
new_theorems: Cardinal.mk_set Cardinal.cantor
---

# Intro

The power set `Set α` has cardinality `2 ^ #α` (a subset is a choice of "in" or "out" for every
element):

    Cardinal.mk_set : #(Set α) = 2 ^ #α

Cantor's theorem, in cardinal form, says every cardinal is strictly smaller than `2` to its power:

    Cardinal.cantor (a : Cardinal) : a < 2 ^ a
-/

open Cardinal

/-- $|\alpha| < |\mathcal{P}(\alpha)|$. -/
theorem cardinality_cantor {α : Type} : #α < #(Set α) := by
  hint "Express `#(Set α)` in terms of `#α`."
  hint (hidden := true) "Rewrite the power set's cardinality: `rw [Cardinal.mk_set]`."
  rw [Cardinal.mk_set]
  hint (hidden := true) "Now `exact Cardinal.cantor #α`."
  exact Cardinal.cantor #α

/-!
# Conclusion

`<` on cardinals means `≤` but not `=`: there is an injection `α → Set α` (namely `a ↦ {a}`)
but no bijection.
-/
