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
goal_form: intro h1 h2
---

# Intro

`linarith` proves goals that follow from the hypotheses by *linear arithmetic*: adding
inequalities and multiplying them by positive constants. It handles `<`, `≤`, `=`, `≥`, `>`,
and proves `False` from contradictory hypotheses.
-/

/-- If $x < y$ and $2y \le 6$, then $x < 3$. -/
theorem numbers_linarith (x y : ℚ) :
    x < y → 2 * y ≤ 6 → x < 3 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint "What does `h2` tell you about `y`?"
  hint (hidden := true) "`h2` gives `y ≤ 3`, and `x < y`."
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

“Linear” means no products of variables: `linarith` treats `x * y` or `x ^ 2` as unknowns.
Extra facts go in brackets: `linarith [h3, h4]`.

# On paper
Multiplying $2y \le 6$ by the positive number $\frac{1}{2}$ gives $y \le 3$. Combined with $x < y$, we get $x < y \le 3$, so $x < 3$.
-/
