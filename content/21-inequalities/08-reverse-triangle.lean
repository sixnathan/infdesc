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
id: inequalities.reverse-triangle
title: The reverse triangle inequality
new_theorems: abs_add_le sub_add_cancel
---

# Intro

**The reverse triangle inequality.** A consequence of the triangle inequality:
$$|x| - |y| \le |x - y|.$$
The triangle inequality is now in your inventory, together with `sub_add_cancel`:

```
abs_add_le a b : |a + b| ≤ |a| + |b|
sub_add_cancel a b : a - b + b = a
```

Any instance of a lemma can become a hypothesis, as in `have h := abs_add_le (2 * a) b`.
-/

/-- **Reverse triangle inequality.** For all real $x, y$: $|x| - |y| \le |x - y|$. -/
theorem inequalities_reverse_triangle (x y : ℝ) : |x| - |y| ≤ |x - y| := by
  hint "Can you write `x` as a sum, one of whose pieces is `x - y`?"
  hint (hidden := true) "`x = (x - y) + y`. Apply the triangle inequality to those pieces."
  hint (hidden := true) "Try `have h := abs_add_le (x - y) y`."
  have h := abs_add_le (x - y) y
  hint "`{h}` mentions `|x - y + y|`. That is just `|x|`."
  hint (hidden := true) "Try `rw [sub_add_cancel] at {h}`."
  rw [sub_add_cancel] at h
  hint "Rearrange."
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

Adding and subtracting the same quantity, here `y`, is a trick you will meet all over analysis.

# On paper
Write $x = (x - y) + y$. By the triangle inequality,
$$|x| = |(x - y) + y| \le |x - y| + |y|.$$
Subtracting $|y|$ from both sides gives $|x| - |y| \le |x - y|$.
-/
