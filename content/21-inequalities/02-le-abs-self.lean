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
id: inequalities.le-abs-self
title: A number is at most its magnitude
new_theorems: le_abs_self neg_abs_le
goal_form: intro h
---

# Intro

Whatever the sign of $x$, $-|x| \le x \le |x|$:

```
le_abs_self x : x ≤ |x|
neg_abs_le x : -|x| ≤ x
```

Feed such facts straight to `linarith`, as in `linarith [le_abs_self a, neg_abs_le b]`.
-/

/-- If $|x| < 3$, then $x < 3$. -/
theorem inequalities_le_abs_self (x : ℝ) :
    |x| < 3 → x < 3 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "How does `x` compare with `|x|`?"
  hint (hidden := true) "Chain `le_abs_self x` with `{h}`, using `linarith`."
  hint (hidden := true) "Try `linarith [le_abs_self x]`."
  linarith [le_abs_self x]

/-!
# Conclusion

`linarith` treats `|x|` as just another variable. The lemma tells it how that variable relates
to `x`.

# On paper
Every real number satisfies $x \le |x|$: if $x \ge 0$ then $|x| = x$, and if $x < 0$ then $x < 0 < -x = |x|$. Hence $x \le |x| < 3$.
-/
