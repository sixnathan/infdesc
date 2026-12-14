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
id: inequalities.cauchy-schwarz
title: Cauchy–Schwarz in the plane
disabled_tactics: nlinarith
---

# Intro

**Cauchy–Schwarz.** The *scalar product* $ac + bd$ of $(a, b)$ and $(c, d)$ is at most the
product of their lengths. Squared:

$$(ac + bd)^2 \le (a^2 + b^2)(c^2 + d^2).$$

> `nlinarith` is switched off for this level.
-/

/-- **Cauchy–Schwarz in $\mathbb{R}^2$.** $(ac + bd)^2 \le (a^2 + b^2)(c^2 + d^2)$. -/
theorem inequalities_cauchy_schwarz (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  hint "Expand the difference of the two sides. Is it obviously non-negative?"
  hint (hidden := true) "It is `(a * d - b * c) ^ 2`. State that with `have`, by `ring`."
  hint (hidden := true) "Try
  `have key : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 = (a * d - b * c) ^ 2 := by ring`."
  have key : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 = (a * d - b * c) ^ 2 := by
    ring
  hint "Now you need `0 ≤ (a * d - b * c) ^ 2`."
  hint (hidden := true) "Squares are non-negative: `sq_nonneg`."
  hint (hidden := true) "Try `have h := sq_nonneg (a * d - b * c)`, then `linarith`."
  have h := sq_nonneg (a * d - b * c)
  linarith

/-!
# Conclusion

The identity used is the two-dimensional case of *Lagrange's identity*. Equality holds exactly
when $ad = bc$, that is, when the vectors are parallel.

# On paper
Expanding both sides,
$$(a^2 + b^2)(c^2 + d^2) - (ac + bd)^2 = a^2d^2 - 2abcd + b^2c^2 = (ad - bc)^2,$$
since the terms $a^2c^2$ and $b^2d^2$ cancel. A square is non-negative, so the difference is non-negative, which is the inequality.
-/
