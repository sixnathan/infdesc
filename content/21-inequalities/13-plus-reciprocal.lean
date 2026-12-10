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
id: inequalities.plus-reciprocal
title: A number plus its reciprocal
disabled_tactics: nlinarith
---

# Intro

Here is a classic: for every positive real `x`,

$$x + \frac{1}{x} \ge 2.$$
-/

/-- For $x > 0$: $x + \frac{1}{x} \ge 2$. -/
theorem inequalities_plus_reciprocal (x : ℝ) (hx : 0 < x) : x + 1 / x ≥ 2 := by
  hint "Look at the difference `x + 1 / x - 2`. Can you write it as a single fraction whose sign
  is obvious?"
  hint (hidden := true) "It equals `(x - 1) ^ 2 / x`, a square over a positive number. State that
  identity with `have`."
  hint (hidden := true) "Write `have h : x + 1 / x - 2 = (x - 1) ^ 2 / x := by` followed by a
  proof on the next lines."
  have h : x + 1 / x - 2 = (x - 1) ^ 2 / x := by
    hint "Clear the denominators, then it is algebra."
    hint (hidden := true) "`field_simp`, then `ring`. (`field_simp` knows `x ≠ 0` from `{hx}`.)"
    field_simp
    ring
  hint "Why is the right-hand side of `{h}` non-negative?"
  hint (hidden := true) "It is a square over a positive number, which `positivity` handles."
  hint (hidden := true) "Try `have h2 : 0 ≤ (x - 1) ^ 2 / x := by positivity`."
  have h2 : 0 ≤ (x - 1) ^ 2 / x := by positivity
  hint "Combine the two facts."
  hint (hidden := true) "`linarith` combines `{h}` and `{h2}`."
  linarith

/-!
# Conclusion

This is AM–GM again in disguise: the geometric mean of `x` and `1/x` is `1`, so their
arithmetic mean is at least `1`.
-/
