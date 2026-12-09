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

The **scalar product** of vectors $(a, b)$ and $(c, d)$ in $\mathbb{R}^2$ is $ac + bd$. The
**Cauchy–Schwarz inequality** bounds it by the product of the lengths; squared, it reads

$$(ac + bd)^2 \le (a^2 + b^2)(c^2 + d^2).$$

**Informal proof.** Expanding, the difference of the two sides is exactly $(ad - bc)^2$, which is
non-negative. (This identity is the two-dimensional case of *Lagrange's identity*.)

`nlinarith` is disabled: prove the identity with `ring`, then conclude with `sq_nonneg` and
`linarith`.
-/

/-- **Cauchy–Schwarz in $\mathbb{R}^2$.** $(ac + bd)^2 \le (a^2 + b^2)(c^2 + d^2)$. -/
theorem inequalities_cauchy_schwarz (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  hint "State the identity:
  `have key : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 = (a * d - b * c) ^ 2 := by ring`."
  have key : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 = (a * d - b * c) ^ 2 := by
    ring
  hint "Now you need `0 ≤ (a * d - b * c) ^ 2`."
  hint (hidden := true) "`have h := sq_nonneg (a * d - b * c)`, then `linarith`."
  have h := sq_nonneg (a * d - b * c)
  linarith

/-!
# Conclusion

Equality holds exactly when $ad = bc$, that is, when the two vectors are parallel.
-/
