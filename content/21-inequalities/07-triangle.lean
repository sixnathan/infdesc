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

Time for the first real theorem of the chapter. The **triangle inequality** says that for all
real numbers `x` and `y`,

$$|x + y| \le |x| + |y|.$$

**Informal proof.** By the `≤` version of the bound you met earlier, it is enough to show
$-(|x| + |y|) \le x + y \le |x| + |y|$. Each half follows by adding the inequalities
$-|x| \le x \le |x|$ and $-|y| \le y \le |y|$.

The Lean proof follows the same plan. The lemma `abs_le : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b` turns
the goal into two linear inequalities.
-/

/-- **Triangle inequality.** For all real $x, y$: $|x + y| \le |x| + |y|$. -/
theorem inequalities_triangle (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  hint "Start with `rw [abs_le]` to turn the goal into two inequalities."
  rw [abs_le]
  hint "Split with `constructor`."
  constructor
  · hint "Lower bound. `linarith` needs to know `-|x| ≤ x` and `-|y| ≤ y`."
    hint (hidden := true) "`linarith [neg_abs_le x, neg_abs_le y]`"
    linarith [neg_abs_le x, neg_abs_le y]
  · hint (hidden := true) "`linarith [le_abs_self x, le_abs_self y]`"
    linarith [le_abs_self x, le_abs_self y]

/-!
# Conclusion

Mathlib calls this result `abs_add_le`; it joins your inventory in the next level.

The name comes from geometry: in the plane, one side of a triangle is never longer than the
other two put together. On the real line the "triangle" is squashed flat.
-/
