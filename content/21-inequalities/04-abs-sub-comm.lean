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
id: inequalities.abs-sub-comm
title: Distance is symmetric
new_theorems: abs_sub_comm
---

# Intro

The distance from `x` to `y` equals the distance from `y` to `x`:

`abs_sub_comm a b : |a - b| = |b - a|`

Because this is an equation, you can `rw` with it. Give it arguments to say *which* occurrence
to flip; `rw [abs_sub_comm]` alone flips the first one Lean finds.
-/

/-- If the distance from $x$ to $y$ is less than $1$, so is the distance from $y$ to $x$. -/
theorem inequalities_abs_sub_comm (x y : ℝ) (h : |x - y| < 1) : |y - x| < 1 := by
  hint "`{h}` measures the same distance as the goal, in the other direction."
  hint (hidden := true) "Flip the goal with `abs_sub_comm`; then it is exactly `{h}`."
  hint (hidden := true) "Try `rw [abs_sub_comm y x]`."
  rw [abs_sub_comm y x]
  hint (hidden := true) "`exact {h}`"
  exact h

/-!
# Conclusion

Symmetry of distance looks trivial on paper, and in Lean it is one rewrite away. It comes up
whenever a hypothesis and a goal measure the same distance in opposite directions.
-/
