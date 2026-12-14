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

```
abs_mul a b : |a * b| = |a| * |b|
```

`norm_num` evaluates the magnitude of an explicit number such as `|-7|`.
-/

/-- For every real $x$, $|-3x| = 3|x|$. -/
theorem inequalities_abs_mul (x : ℝ) : |-3 * x| = 3 * |x| := by
  hint "The left side is the magnitude of a product."
  hint (hidden := true) "Try `rw [abs_mul]`."
  rw [abs_mul]
  hint "One of the magnitudes is of an explicit number."
  hint (hidden := true) "`norm_num` evaluates `|-3|`. Try `norm_num`."
  norm_num

/-!
# Conclusion

Sums have no such rule: `|a + b|` can be smaller than `|a| + |b|`. The triangle inequality is
the best you can say.

# On paper
The magnitude of a product is the product of the magnitudes, so $|-3x| = |-3| \cdot |x| = 3|x|$.
-/
