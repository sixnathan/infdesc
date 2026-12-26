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
goal_form: intro h
---

# Intro

**Unpacking a bound.** A bound on a magnitude is two bounds at once:
$$|a| < b \iff -b < a < b.$$

`abs_lt` states this as an `↔`, so it can be rewritten with. `abs_le` is the `≤` version, and `abs_lt.mp h` gives the conjunction as a term.

> `|x - 2| < 1` says that `x` is within distance `1` of `2`.
-/

/-- If $|x - 2| < 1$ then $1 < x < 3$. -/
theorem inequalities_abs_lt (x : ℝ) :
    |x - 2| < 1 → 1 < x ∧ x < 3 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Unpack `{h}` into two ordinary bounds."
  hint (hidden := true) "Try `rw [abs_lt] at {h}`."
  rw [abs_lt] at h
  hint "Now `{h}` is a conjunction. Take it apart."
  hint (hidden := true) "Try `obtain ⟨h1, h2⟩ := {h}`."
  obtain ⟨h1, h2⟩ := h
  hint "The goal is a conjunction too."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Each half follows linearly from your hypotheses."
    hint (hidden := true) "Try `linarith` on each half."
    linarith
  · linarith

/-!
# Conclusion

To prove a bound `|a| < b`, run the same move on the goal: `rw [abs_lt]`, then `constructor`.

# On paper
Since $|x - 2| < 1$, we have $-1 < x - 2 < 1$. Adding $2$ throughout gives $1 < x$ and $x < 3$.
-/
