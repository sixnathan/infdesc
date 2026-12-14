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
id: gym-drills.pow-42-150-mod-23
title: 42 to the power 150 modulo 23
difficulty: 2
tags: number-theory congruences
---
-/

/-- $42^{150} \equiv 8 \pmod{23}$. -/
theorem drill_pow_42_150_mod_23 : 42 ^ 150 ≡ 8 [MOD 23] := by
  hint (hidden := true) "Find the first power of 19 that is 1 modulo 23, then split the exponent."
  hint (hidden := true) "Lean can evaluate the remainder of a concrete power directly."
  hint (hidden := true) "Try `decide`."
  decide

/-!
# On paper
Work modulo $23$. First $42 \equiv 19$. Computing successive powers, the first power of $19$ that is $\equiv 1$ is $19^{22}$ (it divides $22$, as Fermat's little theorem predicts). Since $150 = 22 \cdot 6 + 18$, we get $42^{150} = (42^{22})^{6} \cdot 42^{18} \equiv 1^{6} \cdot 19^{18} \equiv 8 \pmod{23}$, where $19^{18} \equiv 8$ is a short computation.
-/
