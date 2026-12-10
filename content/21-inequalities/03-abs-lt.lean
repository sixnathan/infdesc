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
id: inequalities.abs-lt
title: Unpacking a magnitude bound
new_theorems: abs_lt abs_le
---

# Intro

A bound on a magnitude is really two bounds at once:

$$|a| < b \iff -b < a < b.$$

Lean's version is `abs_lt : |a| < b ↔ -b < a ∧ a < b` (and `abs_le` for `≤`). Since it is an
`↔`, you can `rw [abs_lt] at h` to turn `h` into a conjunction, or use `abs_lt.mp h` to get the
conjunction as a term.

Geometrically, `|x - 2| < 1` says *the distance from `x` to `2` is less than `1`*: `x` lies in the
open interval from `1` to `3`.
-/

/-- If $|x - 2| < 1$ then $1 < x < 3$. -/
theorem inequalities_abs_lt (x : ℝ) (h : |x - 2| < 1) : 1 < x ∧ x < 3 := by
  hint "A bound on a magnitude is two ordinary bounds. Unpack `{h}`."
  hint (hidden := true) "Try `rw [abs_lt] at {h}`."
  rw [abs_lt] at h
  hint "Now `{h}` is a conjunction. Take it apart."
  hint (hidden := true) "Try `obtain ⟨h1, h2⟩ := {h}`."
  obtain ⟨h1, h2⟩ := h
  hint "The goal is a conjunction too."
  hint (hidden := true) "Split it with `constructor`."
  constructor
  · hint "Each half is a linear consequence of your hypotheses."
    hint (hidden := true) "`linarith` finishes each half."
    linarith
  · linarith

/-!
# Conclusion

To *prove* a bound `|a| < b`, run the same move on the goal: `rw [abs_lt]` and then `constructor`.
You will do that many times in the next world.
-/
