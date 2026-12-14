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
id: gym-drills.divides-12-pow-16-minus-8-pow-16
title: 4 divides 12^16 - 8^16
difficulty: 1
tags: number-theory divisibility
---
-/

/-- $4 \mid 12^{16} - 8^{16}$. -/
theorem drill_divides_12_pow_16_minus_8_pow_16 : 4 ∣ 12 ^ 16 - 8 ^ 16 := by
  hint (hidden := true) "Reduce 12 modulo 4: it is congruent to something simple."
  hint (hidden := true) "Both sides are concrete numbers, so Lean can check the divisibility by computation."
  hint (hidden := true) "Try `decide`."
  decide

/-!
# On paper
Since $4 \mid 12 - 8 = 4$, we have $12 \equiv 8 \pmod{4}$, hence $12^{16} \equiv 8^{16} \pmod{4}$ (congruences may be multiplied, so they may be raised to powers). So $4$ divides $12^{16} - 8^{16}$, which is a natural number because $12 > 8$.
-/
