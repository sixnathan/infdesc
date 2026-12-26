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
goal_form: intro hx
---

# Intro

**Clearing denominators.** `ring` cannot prove $\frac{x}{x} = 1$, which needs $x \ne 0$.
`field_simp` multiplies out the denominators, using `≠ 0` facts it finds or proves, and usually
leaves an equation for `ring`:

```
field_simp
```
-/

/-- For $x \ne 0$: $\dfrac{(x-1)^2}{x} = x - 2 + \dfrac{1}{x}$. -/
theorem inequalities_field_simp (x : ℝ) :
    x ≠ 0 → (x - 1) ^ 2 / x = x - 2 + 1 / x := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hx`."
  intro hx
  hint "There are denominators in the way."
  hint (hidden := true) "Try `field_simp`."
  field_simp
  hint "What is left is a polynomial identity."
  hint (hidden := true) "Try `ring`."
  ring

/-!
# Conclusion

If `field_simp` cannot find a needed `≠ 0` fact, it leaves the fraction alone. Prove the fact
first with `have`.

# On paper
Since $x \ne 0$, we may put the right side over the common denominator $x$:
$$x - 2 + \frac{1}{x} = \frac{x^2 - 2x + 1}{x} = \frac{(x - 1)^2}{x},$$
which is the left side.
-/
