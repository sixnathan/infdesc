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
id: inequalities.abs-mul
title: Magnitude of a product
new_theorems: abs_mul
disabled_tactics: simp
---

# Intro

Magnitude turns products into products:

`abs_mul a b : |a * b| = |a| * |b|`

`norm_num` knows how to evaluate the magnitude of an explicit number such as `|-7|`.
-/

/-- For every real $x$, $|-3x| = 3|x|$. -/
theorem inequalities_abs_mul (x : ℝ) : |-3 * x| = 3 * |x| := by
  hint "The left-hand side is the magnitude of a product."
  hint (hidden := true) "Split it with `rw [abs_mul]`."
  rw [abs_mul]
  hint "One of the magnitudes is of an explicit number."
  hint (hidden := true) "The goal is `|-3| * |x| = 3 * |x|`; `norm_num` evaluates `|-3|`."
  norm_num

/-!
# Conclusion

There is no such rule for sums: `|a + b|` can be strictly smaller than `|a| + |b|`. The best you
can say is the triangle inequality, which you will prove shortly.
-/
