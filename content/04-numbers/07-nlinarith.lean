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
id: numbers.nlinarith
title: Squares are non-negative
new_tactics: nlinarith
new_theorems: sq_nonneg
blocked_theorems: two_mul_le_add_sq
---

# Intro

`nlinarith` is a stronger `linarith` that also multiplies hypotheses together, so it can handle
some non-linear goals. It works best when you hand it the key fact. The theorem
`sq_nonneg a : 0 ≤ a ^ 2` is now in your inventory: pass the instance you need in square
brackets, like `nlinarith [sq_nonneg (a + b)]`.
-/

/-- For all real numbers $x, y$: $2xy \le x^2 + y^2$. -/
theorem numbers_nlinarith (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  hint "Squares are non-negative. Which square, expanded, contains the term `2 * x * y`?"
  hint (hidden := true) "`(x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2` is non-negative. Give that fact to `nlinarith`."
  hint (hidden := true) "Try `nlinarith [sq_nonneg (x - y)]`."
  nlinarith [sq_nonneg (x - y)]

/-!
# Conclusion

This is the simplest case of the inequality of arithmetic and geometric means, which you will
meet again in the chapter on real numbers.
-/
