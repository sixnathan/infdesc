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
id: inequalities.abs-nonneg
title: Magnitudes are never negative
new_theorems: abs_nonneg abs_eq_zero
---

# Intro

Two more basic facts:

* `abs_nonneg a : 0 ≤ |a|`
* `abs_eq_zero : |a| = 0 ↔ a = 0`

In this level, two magnitudes add up to zero, and you show that one of the numbers is zero.
-/

/-- If $|x| + |y| = 0$ then $x = 0$. -/
theorem inequalities_abs_nonneg (x y : ℝ) (h : |x| + |y| = 0) : x = 0 := by
  hint "What do you know about the signs of `|x|` and `|y|`?"
  hint (hidden := true) "Both are non-negative. Record that as hypotheses."
  hint (hidden := true) "Try `have hx := abs_nonneg x`, and the same for `y`."
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  hint "A sum of two non-negative numbers is zero. What must `|x|` be?"
  hint (hidden := true) "Try `have h0 : |x| = 0 := by linarith`."
  have h0 : |x| = 0 := by linarith
  hint "Which lemma turns `|x| = 0` into `x = 0`?"
  hint (hidden := true) "Finish with `exact abs_eq_zero.mp {h0}`."
  exact abs_eq_zero.mp h0

/-!
# Conclusion

`abs_nonneg` is also known to `positivity`, which proves goals such as `0 < |c| + 1` outright.
-/
