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
id: numbers.linarith
title: Chaining inequalities
new_tactics: linarith
---

# Intro

The tactic `linarith` proves a goal that follows from the hypotheses by *linear* arithmetic:
adding inequalities together and multiplying them by positive constants. It works with `<`,
`≤`, `=`, `≥`, `>` (and proves `False` from contradictory hypotheses).
-/

/-- If $x < y$ and $2y \le 6$, then $x < 3$. -/
theorem numbers_linarith (x y : ℚ) (h1 : x < y) (h2 : 2 * y ≤ 6) : x < 3 := by
  hint "How does the goal follow from `h1` and `h2`? What does `h2` tell you about `y`?"
  hint (hidden := true) "`h2` gives `y ≤ 3`, and `x < y`, so `x < 3`. Combining inequalities like this is linear arithmetic."
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

"Linear" means no products of variables: `linarith` treats something like `x * y` or `x ^ 2`
as an unknown it knows nothing about. You can feed it extra facts in brackets:
`linarith [h3, h4]`.
-/
