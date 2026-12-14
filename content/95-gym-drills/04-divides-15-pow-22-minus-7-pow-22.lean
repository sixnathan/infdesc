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
id: gym-drills.divides-15-pow-22-minus-7-pow-22
title: 22 divides 15^22 - 7^22
difficulty: 1
tags: number-theory divisibility
---
-/

/-- $22 \mid 15^{22} - 7^{22}$. -/
theorem drill_divides_15_pow_22_minus_7_pow_22 : 22 ∣ 15 ^ 22 - 7 ^ 22 := by
  hint (hidden := true) "Reduce 15 modulo 22: it is congruent to something simple."
  hint (hidden := true) "Both sides are concrete numbers, so Lean can check the divisibility by computation."
  hint (hidden := true) "Try `decide`."
  decide

/-!
# On paper
We have $15 \equiv -7 \pmod{22}$ since $22 = 15 + 7$. The exponent $22$ is even, so $15^{22} \equiv (-7)^{22} = 7^{22} \pmod{22}$. Hence $22$ divides $15^{22} - 7^{22}$, a natural number since $15 > 7$.
-/
