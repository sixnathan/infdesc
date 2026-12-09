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

From now on you may use the triangle inequality as `abs_add_le a b : |a + b| ≤ |a| + |b|`.

A useful consequence is the **reverse triangle inequality**:

$$|x| - |y| \le |x - y|.$$

**Informal proof.** Write $x = (x - y) + y$ and apply the triangle inequality:
$|x| = |(x - y) + y| \le |x - y| + |y|$. Rearrange.

In Lean, ask for the instance of `abs_add_le` you need, then simplify `x - y + y` to `x` with
the lemma `sub_add_cancel a b : a - b + b = a`.
-/

/-- **Reverse triangle inequality.** For all real $x, y$: $|x| - |y| \le |x - y|$. -/
theorem inequalities_reverse_triangle (x y : ℝ) : |x| - |y| ≤ |x - y| := by
  hint "Get the triangle inequality for the pieces `x - y` and `y`:
  `have h := abs_add_le (x - y) y`."
  have h := abs_add_le (x - y) y
  hint "`{h}` mentions `|x - y + y|`. Clean it up with `rw [sub_add_cancel] at {h}`."
  rw [sub_add_cancel] at h
  hint (hidden := true) "Now `linarith`."
  linarith

/-!
# Conclusion

The trick of adding and subtracting the same quantity, here `y`, is everywhere in analysis. You
will use it again to prove that limits are unique.
-/
