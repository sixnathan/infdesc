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
id: numbers.rfl
title: True by calculation
new_tactics: rfl
new_definitions: Eq
---

# Intro

Some equations hold because both sides compute to the same value. `rfl` (reflexivity) proves
`a = b` when `a` and `b` are *definitionally equal*, for example because they reduce to the same
number. It also proves `x = x` for any `x`.
-/

/-- $2 + 3 = 5$ in the natural numbers. -/
theorem numbers_rfl : (2 : ℕ) + 3 = 5 := by
  hint "Both sides evaluate to the same natural number."
  hint (hidden := true) "Try `rfl`."
  rfl

/-!
# Conclusion

`(2 : ℕ)` picks the number system: a bare `2` could be natural, integer, rational or real.
`rfl` cannot prove `x + y = y + x`. That needs an argument. An equation turns around with
`.symm`: from `h : a = b`, `h.symm : b = a`.

# On paper
Both sides denote the same natural number: computing $2 + 3$ gives $5$. Hence $2 + 3 = 5$.
-/
