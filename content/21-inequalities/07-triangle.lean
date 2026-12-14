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
id: inequalities.triangle
title: The triangle inequality
provides: true
---

# Intro

**The triangle inequality.** For all real `x` and `y`,

$$|x + y| \le |x| + |y|.$$

Everything you need has appeared in the last few levels.
-/

/-- **Triangle inequality.** For all real $x, y$: $|x + y| \le |x| + |y|$. -/
theorem inequalities_triangle (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  hint "The goal bounds a magnitude. What is such a bound, really?"
  hint (hidden := true) "Two bounds at once. `abs_le` turns the goal into them."
  hint (hidden := true) "Try `rw [abs_le]`."
  rw [abs_le]
  hint "Prove the two halves separately."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Lower bound. Which facts bound `x` and `y` from below by their magnitudes?"
    hint (hidden := true) "`linarith` needs `-|x| ≤ x` and `-|y| ≤ y`."
    hint (hidden := true) "Try `linarith [neg_abs_le x, neg_abs_le y]`."
    linarith [neg_abs_le x, neg_abs_le y]
  · hint "Upper bound: the same idea, the other way round."
    hint (hidden := true) "Try `linarith [le_abs_self x, le_abs_self y]`."
    linarith [le_abs_self x, le_abs_self y]

/-!
# Conclusion

Mathlib calls it `abs_add_le`. In the plane, no side of a triangle is longer than the other two
together; on the line the triangle is squashed flat.

# On paper
Since $|a| \le b$ is equivalent to $-b \le a \le b$, it suffices to show $-(|x| + |y|) \le x + y \le |x| + |y|$. Every real satisfies $-|x| \le x \le |x|$, and likewise $-|y| \le y \le |y|$. Adding these two pairs of inequalities gives both bounds.
-/
