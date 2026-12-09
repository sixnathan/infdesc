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
id: numbers.positivity
title: Positive by construction
new_tactics: positivity
---

# Intro

A square of a real number is never negative, and adding a positive number makes the result
positive. The tactic `positivity` proves goals of the form `0 < e`, `0 ≤ e` or `e ≠ 0` by
looking at how the expression `e` is built: squares are non-negative, sums of non-negative
and positive numbers are positive, and so on.
-/

/-- For every real number $x$: $0 < x^2 + 1$. -/
theorem numbers_positivity (x : ℝ) : 0 < x ^ 2 + 1 := by
  hint "Each piece of `x ^ 2 + 1` has a known sign."
  hint (hidden := true) "Try `positivity`."
  positivity

/-!
# Conclusion

`positivity` reasons only about the shape of the expression. It would fail on `0 < x - 1`,
even if a hypothesis says `x > 1`: that is a job for `linarith`.
-/
