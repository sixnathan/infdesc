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
id: equivalence-relations.fractions
title: Fractions
new_theorems: mul_left_cancel₀
---

# Intro

Fractions are pairs of integers, with `a/b` and `c/d` counting as the same when
`a * d = b * c`. Reflexivity and symmetry are easy; transitivity is where the nonzero
denominators matter.

**Claim.** If `a * d = b * c` and `c * f = d * e`, and `d ≠ 0`, then `a * f = b * e`.

Multiply the goal by `d`: `d * (a * f) = (a * d) * f = b * c * f = b * (d * e) = d * (b * e)`.
Then cancel `d`:

    mul_left_cancel₀ : d ≠ 0 → d * x = d * y → x = y

A `calc` block (from the Numbers world) is a good way to write the chain of equalities.
-/

/-- Transitivity of equality of fractions: if $a/b = c/d$ and $c/d = e/f$ with $d \neq 0$,
then $a/b = e/f$, in cross-multiplied form. -/
theorem eqrel_fractions (a b c d e f : ℤ) (hd : d ≠ 0) (h1 : a * d = b * c)
    (h2 : c * f = d * e) : a * f = b * e := by
  hint "Reduce to the equation multiplied by `d`: `apply mul_left_cancel₀ hd`."
  apply mul_left_cancel₀ hd
  hint "Now prove `d * (a * f) = d * (b * e)` by a chain of equalities. Start with
    `calc d * (a * f) = (a * d) * f := by ring`."
  hint (hidden := true) "
    calc d * (a * f) = (a * d) * f := by ring
      _ = b * (c * f) := by rw [h1]; ring
      _ = d * (b * e) := by rw [h2]; ring"
  calc d * (a * f) = (a * d) * f := by ring
    _ = b * (c * f) := by rw [h1]; ring
    _ = d * (b * e) := by rw [h2]; ring

/-!
# Conclusion

This is exactly how the rational numbers can be built: `ℚ` is the set of pairs `(a, b)`
with `b ≠ 0`, divided up into classes by this equivalence relation.
-/
