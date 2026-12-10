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
id: countable.rationals
title: The rationals
new_theorems: Rat.num_div_den
blocked_theorems: Encodable.countable inferInstance Rat.instEncodable not_uncountable_iff Cardinal.mk_le_aleph0_iff
---

# Intro

The rationals are dense: between any two there are infinitely many more. Even so, `ℚ` is
countable!

Every rational `q` is a fraction `q.num / q.den` of an integer numerator and a natural-number
denominator:

    Rat.num_div_den q : (q.num : ℚ) / (q.den : ℚ) = q

Lean knows that products of countable types, such as `ℤ × ℕ`, are countable.
-/

/-- $\mathbb{Q}$ is countable. -/
theorem countable_rationals : Countable ℚ := by
  hint "The same idea as for `ℤ` works: map a countable type onto `ℚ`."
  hint (hidden := true) "Every rational is an integer divided by a natural, so `(a, b) ↦ a / b` is
    a surjection `ℤ × ℕ → ℚ`."
  hint (hidden := true) "Try
    `apply Function.Surjective.countable (f := fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)`."
  apply Function.Surjective.countable (f := fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)
  hint (hidden := true) "Take an arbitrary rational: `intro q`."
  intro q
  hint "Which pair maps to `q`?"
  hint (hidden := true) "Pick the numerator and denominator of `q`: `use (q.num, q.den)`."
  use (q.num, q.den)
  hint (hidden := true) "This is `Rat.num_div_den q`."
  exact Rat.num_div_den q

/-!
# Conclusion

Many pairs hit the same rational (`1/2 = 2/4`), but a surjection is allowed to repeat itself.
-/
