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
id: inequalities.boss
title: Boss: Cauchy–Schwarz in space
---

# Intro

**Boss level.** Prove the Cauchy–Schwarz inequality in $\mathbb{R}^3$:

$$(ax + by + cz)^2 \le (a^2 + b^2 + c^2)(x^2 + y^2 + z^2).$$

This time `nlinarith` is available. It is `linarith` with extra power: it also multiplies pairs
of hypotheses together. It works much better when you give it the right squares to start from,
as in `nlinarith [sq_nonneg (p - q), sq_nonneg (p + q)]`.
-/

/-- **Cauchy–Schwarz in $\mathbb{R}^3$.** -/
theorem inequalities_boss (a b c x y z : ℝ) :
    (a * x + b * y + c * z) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  hint "Mimic the last level. What is the difference of the two sides?"
  hint (hidden := true) "In three dimensions, the difference is a sum of three squares, one for
  each pair of coordinates."
  hint (hidden := true) "They are `(a * y - b * x) ^ 2`, `(a * z - c * x) ^ 2` and `(b * z - c * y) ^ 2`.
  Try `nlinarith [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x), sq_nonneg (b * z - c * y)]`."
  nlinarith [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x), sq_nonneg (b * z - c * y)]

/-!
# Conclusion

Well done! The general Cauchy–Schwarz inequality, $|u \cdot v| \le \|u\|\,\|v\|$, holds in every
dimension, with essentially the same proof (Lagrange's identity, or a quadratic-in-$t$ argument).

You now have the language of distance on the real line. Next stop: sequences that get as close as
you like to a limit.
-/
