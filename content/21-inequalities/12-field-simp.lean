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
id: inequalities.field-simp
title: Clearing denominators
new_tactics: field_simp
---

# Intro

`ring` proves identities in commutative rings, but it does not know that $\frac{x}{x} = 1$ —
that needs $x \ne 0$. The tactic `field_simp` multiplies out all denominators, using any
hypotheses of the form `x ≠ 0` it can find (or prove), and usually leaves an equation that
`ring` can finish.

The standard combination is therefore `field_simp` followed by `ring`.
-/

/-- For $x \ne 0$: $\dfrac{(x-1)^2}{x} = x - 2 + \dfrac{1}{x}$. -/
theorem inequalities_field_simp (x : ℝ) (hx : x ≠ 0) : (x - 1) ^ 2 / x = x - 2 + 1 / x := by
  hint "There are denominators in the way."
  hint (hidden := true) "Clear them with `field_simp`."
  field_simp
  hint "What is left is a polynomial identity."
  hint (hidden := true) "Finish with `ring`."
  ring

/-!
# Conclusion

If `field_simp` cannot find a needed `≠ 0` fact, it leaves the fraction alone. Proving the fact
first with `have` usually fixes that.
-/
