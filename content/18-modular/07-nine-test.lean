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
id: modular.nine-test
title: Casting out nines
disabled_tactics: simp
---

# Intro

A number is divisible by `9` exactly when its digit sum is. The reason: `10 ≡ 1 (mod 9)`, so
every power of `10` is too, and a number is congruent to its digit sum. Here is the
three-digit case.
-/

/-- A three-digit number is congruent to its digit sum modulo $9$. -/
theorem modular_nine_test (a b c : ℤ) : 100 * a + 10 * b + c ≡ a + b + c [ZMOD 9] := by
  hint "Turn the congruence into a divisibility."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd]`."
  rw [Int.modEq_iff_dvd]
  hint "Simplify the difference, and watch the sign."
  hint (hidden := true) "It is `-99 * a - 9 * b = 9 * (-(11 * a + b))`."
  hint (hidden := true) "Try `use -(11 * a + b)`, then `ring`."
  use -(11 * a + b)
  ring

/-!
# Conclusion

The same idea gives the test for `3`, and `10 ≡ -1 (mod 11)` gives the alternating digit sum
test for `11`.

# On paper

We compute the difference:
$$(100a + 10b + c) - (a + b + c) = 99a + 9b = 9(11a + b).$$
Since $11a + b$ is an integer, $9$ divides the difference, so
$100a + 10b + c \equiv a + b + c$ (mod $9$).
-/
