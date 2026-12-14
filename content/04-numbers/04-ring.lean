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
id: numbers.ring
title: Algebra
new_tactics: ring
blocked_theorems: add_sq add_pow_two add_sq'
---

# Intro

`ring` proves any equation that follows from the laws of algebra alone (commutativity,
associativity, distributivity) in `ℕ`, `ℤ`, `ℚ`, `ℝ` and similar number systems.

Write powers with `^`: `a ^ 2` is $a^2$.
-/

/-- For all integers $a, b$: $(a + b)^2 = a^2 + 2ab + b^2$. -/
theorem numbers_ring (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  hint "This identity uses only the laws of algebra."
  hint (hidden := true) "Try `ring`."
  ring

/-!
# Conclusion

`ring` ignores hypotheses. If an equation needs one, `rw` with it first, then call `ring`.

# On paper
Let $a, b$ be integers. Using distributivity twice, then commutativity of multiplication to identify $ba$ with $ab$,
$$(a + b)^2 = (a + b)(a + b) = a^2 + ab + ba + b^2 = a^2 + 2ab + b^2.$$
-/
