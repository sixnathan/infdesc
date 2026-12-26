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
id: inequalities.plus-reciprocal
title: A number plus its reciprocal
disabled_tactics: nlinarith
goal_form: intro hx
---

# Intro

A classic: for every positive real $x$,

$$x + \frac{1}{x} \ge 2.$$
-/

/-- For $x > 0$: $x + \frac{1}{x} \ge 2$. -/
theorem inequalities_plus_reciprocal (x : ℝ) :
    0 < x → x + 1 / x ≥ 2 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hx`."
  intro hx
  hint "Can `x + 1 / x - 2` be written as one fraction with an obvious sign?"
  hint (hidden := true) "It equals `(x - 1) ^ 2 / x`. State that with `have`."
  hint (hidden := true) "Try `have h : x + 1 / x - 2 = (x - 1) ^ 2 / x := by`, with
  the proof on the next lines."
  have h : x + 1 / x - 2 = (x - 1) ^ 2 / x := by
    hint "Clear the denominators, then it is algebra."
    hint (hidden := true) "`field_simp` knows `x ≠ 0` from `{hx}`. Try `field_simp`, then `ring`."
    field_simp
    ring
  hint "Why is the right side of `{h}` non-negative?"
  hint (hidden := true) "A square over a positive number: `positivity` handles that."
  hint (hidden := true) "Try `have h2 : 0 ≤ (x - 1) ^ 2 / x := by positivity`."
  have h2 : 0 ≤ (x - 1) ^ 2 / x := by positivity
  hint "Combine the two facts."
  hint (hidden := true) "`linarith` combines `{h}` and `{h2}`. Try `linarith`."
  linarith

/-!
# Conclusion

AM–GM again in disguise: the geometric mean of $x$ and $\frac{1}{x}$ is $1$, so their arithmetic
mean is at least $1$.

# On paper
Since $x > 0$, $x \ne 0$, and over the common denominator $x$,
$$x + \frac{1}{x} - 2 = \frac{x^2 - 2x + 1}{x} = \frac{(x - 1)^2}{x}.$$
The numerator is a square, hence non-negative, and the denominator is positive, so this fraction is non-negative. Therefore $x + \frac{1}{x} \ge 2$.
-/
