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
goal_form: intro h
---

# Intro

Two more basic facts:

```
abs_nonneg a : 0 ≤ |a|
abs_eq_zero : |a| = 0 ↔ a = 0
```
-/

/-- If $|x| + |y| = 0$ then $x = 0$. -/
theorem inequalities_abs_nonneg (x y : ℝ) :
    |x| + |y| = 0 → x = 0 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "What do you know about the signs of `|x|` and `|y|`?"
  hint (hidden := true) "Both are non-negative. Record that as hypotheses."
  hint (hidden := true) "Try `have hx := abs_nonneg x` and `have hy := abs_nonneg y`."
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  hint "Two non-negative numbers add up to zero. What must `|x|` be?"
  hint (hidden := true) "Try `have h0 : |x| = 0 := by linarith`."
  have h0 : |x| = 0 := by linarith
  hint "Which lemma turns `|x| = 0` into `x = 0`?"
  hint (hidden := true) "Try `exact abs_eq_zero.mp {h0}`."
  exact abs_eq_zero.mp h0

/-!
# Conclusion

`positivity` knows `abs_nonneg` too, so it proves goals such as `0 < |c| + 1` outright.

# On paper
Magnitudes are non-negative, so $|x| \ge 0$ and $|y| \ge 0$. From $|x| + |y| = 0$ we get $|x| = -|y| \le 0$, and together with $|x| \ge 0$ this gives $|x| = 0$. The only real number with magnitude $0$ is $0$ (if $x \ne 0$, then $|x|$ is $x$ or $-x$, neither of which is $0$). Hence $x = 0$.
-/
