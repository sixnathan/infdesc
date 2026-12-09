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
id: cardinal-arithmetic.aleph0-add
title: Aleph-null plus aleph-null
new_definitions: Cardinal.aleph0
new_theorems: Cardinal.mk_nat Cardinal.aleph0_add_aleph0
disabled_tactics: simp norm_num ring
blocked_theorems: Cardinal.mk_eq_aleph0 Cardinal.mk_denumerable
---

# Intro

The cardinality of `ℕ` is called **ℵ₀** ("aleph-null"; type `\aleph0` or `ℵ₀`):

    Cardinal.mk_nat : #ℕ = ℵ₀

Infinite arithmetic is strange: two copies of `ℕ` are no more than one copy (send the left copy
to the evens and the right copy to the odds):

    Cardinal.aleph0_add_aleph0 : ℵ₀ + ℵ₀ = ℵ₀
-/

open Cardinal

/-- $|\mathbb{N} \sqcup \mathbb{N}| = \aleph_0$. -/
theorem cardinal_arithmetic_aleph0_add : #(ℕ ⊕ ℕ) = ℵ₀ := by
  hint "Write the disjoint union as a sum, then use the two facts above."
  hint (hidden := true) "`rw [← Cardinal.add_def, Cardinal.mk_nat, Cardinal.aleph0_add_aleph0]`."
  rw [← Cardinal.add_def, Cardinal.mk_nat, Cardinal.aleph0_add_aleph0]

/-!
# Conclusion

So `ℵ₀ + ℵ₀ = ℵ₀`, and you cannot cancel: `ℵ₀ + ℵ₀ = ℵ₀ + 0` does not imply `ℵ₀ = 0`.
-/
