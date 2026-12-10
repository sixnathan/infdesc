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
id: inequalities.gcongr
title: Comparing like with like
new_tactics: gcongr
disabled_tactics: linarith nlinarith positivity
---

# Intro

Suppose you know `x ≤ y` and want `x ^ 2 + 1 ≤ y ^ 2 + 1`. The two sides have the same *shape*;
they differ only where `x` is replaced by `y`. The tactic `gcongr` ("generalised congruence")
exploits this: it strips away the common shape and leaves you to compare the parts that differ.
It also uses hypotheses that close those comparisons outright, and it tries to discharge
side conditions (such as `0 ≤ x`, needed for squaring to preserve order) by itself.

`linarith`, `nlinarith` and `positivity` are switched off for this level.
-/

/-- If $0 \le x \le y$ then $x^2 + 1 \le y^2 + 1$. -/
theorem inequalities_gcongr (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 + 1 ≤ y ^ 2 + 1 := by
  hint "Both sides have the same shape, `_ ^ 2 + 1`."
  hint (hidden := true) "Try `gcongr`."
  gcongr

/-!
# Conclusion

`gcongr` reduced the goal to `x ≤ y`, found it among the hypotheses, and checked the side
condition `0 ≤ x` (squaring only preserves order for non-negative numbers) the same way.
-/
