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
id: division.diophantine-none
title: An equation with no solutions
disabled_tactics: omega decide
---

# Intro

Does `6 * x + 9 * y = 4` have integer solutions? No: whatever `x` and `y` are, the left side
is a multiple of `3`, and `4` is not.

Proof by contradiction: assume a solution, deduce `3 ∣ 4`, and refute that by computation.
`norm_num` can decide divisibility between specific numbers.
-/

/-- The equation $6x + 9y = 4$ has no integer solutions. -/
theorem division_diophantine_none : ¬ ∃ x y : ℤ, 6 * x + 9 * y = 4 := by
  hint "Assume a solution: `rintro ⟨x, y, h⟩`."
  rintro ⟨x, y, h⟩
  hint "Now show `(3 : ℤ) ∣ 4`."
  hint (hidden := true) "`have h3 : (3 : ℤ) ∣ 4 := by use 2 * x + 3 * y; linarith`."
  have h3 : (3 : ℤ) ∣ 4 := by
    use 2 * x + 3 * y
    linarith
  hint "`norm_num at h3` knows that `3` does not divide `4`."
  norm_num at h3

/-!
# Conclusion

In general, `a * x + b * y = c` has a solution only if `gcd(a, b) ∣ c`. The boss of this world
shows that this condition is also enough.
-/
