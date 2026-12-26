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
goal_form: intro hx h
---

# Intro

`x ^ 2 + 1 ≤ y ^ 2 + 1` follows from `x ≤ y` because both sides have the same *shape*.
`gcongr` (*generalised congruence*) strips the common shape and leaves the parts that differ. It
closes those with hypotheses when it can, and tries side conditions such as `0 ≤ x` itself:

```
gcongr
```

> `linarith`, `nlinarith` and `positivity` are switched off for this level.
-/

/-- If $0 \le x \le y$ then $x^2 + 1 \le y^2 + 1$. -/
theorem inequalities_gcongr (x y : ℝ) :
    0 ≤ x → x ≤ y → x ^ 2 + 1 ≤ y ^ 2 + 1 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hx h`."
  intro hx h
  hint "Both sides have the same shape, `_ ^ 2 + 1`."
  hint (hidden := true) "Try `gcongr`."
  gcongr

/-!
# Conclusion

`gcongr` reduced the goal to `x ≤ y` and found it among the hypotheses. It checked `0 ≤ x` the
same way: squaring preserves order only for non-negative numbers.

# On paper
Since $0 \le x \le y$, multiplying $x \le y$ by $x \ge 0$ gives $x^2 \le xy$, and multiplying it by $y \ge 0$ gives $xy \le y^2$. So $x^2 \le y^2$, and adding $1$ to both sides gives $x^2 + 1 \le y^2 + 1$.
-/
