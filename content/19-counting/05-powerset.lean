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
id: counting.powerset
title: Counting subsets
new_theorems: Finset.card_powerset
new_definitions: Finset.powerset
disabled_tactics: simp norm_num decide
---

# Intro

How many subsets does an $n$-element set have? Build a subset by going through the elements one
at a time and deciding *in* or *out*. That is $n$ independent two-way choices, so by the product
principle there are $2^n$ subsets.

Lean's `s.powerset` is the finset of all subsets of `s`, and

    Finset.card_powerset : s.powerset.card = 2 ^ s.card
-/

/-- A 3-element set has 8 subsets. -/
theorem counting_powerset (s : Finset ℕ) (h : s.card = 3) : s.powerset.card = 8 := by
  hint "Express the number of subsets in terms of `s.card`."
  hint (hidden := true) "Rewrite with `Finset.card_powerset`, then with `{h}`."
  hint (hidden := true) "Try `rw [Finset.card_powerset, {h}]`."
  rw [Finset.card_powerset, h]
  hint "The goal is `2 ^ 3 = 8`: both sides are concrete numbers."
  hint (hidden := true) "`rfl` asks Lean to compute both sides."
  rfl

/-!
# Conclusion

`rfl` closes an equation whose two sides compute to the same value. That works for small
concrete numbers like `2 ^ 3`.
-/
