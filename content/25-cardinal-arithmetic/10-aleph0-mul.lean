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
id: cardinal-arithmetic.aleph0-mul
title: Aleph-null squared
new_theorems: Cardinal.aleph0_mul_aleph0
disabled_tactics: simp norm_num ring
blocked_theorems: Cardinal.mk_eq_aleph0 Cardinal.mk_denumerable
---

# Intro

You showed in the countable world that `ℕ × ℕ` is countable. In cardinal language:

    Cardinal.aleph0_mul_aleph0 : ℵ₀ * ℵ₀ = ℵ₀
-/

open Cardinal

/-- $|\mathbb{N} \times \mathbb{N}| = |\mathbb{N}|$. -/
theorem cardinal_arithmetic_aleph0_mul : #(ℕ × ℕ) = #ℕ := by
  hint "Rewrite the product as a multiplication of cardinals, then replace `#ℕ` by `ℵ₀`."
  hint (hidden := true) "`rw [← Cardinal.mul_def, Cardinal.mk_nat, Cardinal.aleph0_mul_aleph0]`."
  rw [← Cardinal.mul_def, Cardinal.mk_nat, Cardinal.aleph0_mul_aleph0]

/-!
# Conclusion

`rw [Cardinal.mk_nat]` rewrote *every* `#ℕ`, including the one on the right-hand side.
-/
