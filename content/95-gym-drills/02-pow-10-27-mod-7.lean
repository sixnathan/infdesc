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
id: gym-drills.pow-10-27-mod-7
title: 10 to the power 27 modulo 7
difficulty: 1
tags: number-theory congruences
---
-/

/-- $10^{27} \equiv 6 \pmod{7}$. -/
theorem drill_pow_10_27_mod_7 : 10 ^ 27 ≡ 6 [MOD 7] := by
  hint (hidden := true) "Find the first power of 3 that is 1 modulo 7, then split the exponent."
  hint (hidden := true) "Lean can evaluate the remainder of a concrete power directly."
  hint (hidden := true) "Try `decide`."
  decide

/-!
# On paper
Work modulo $7$. First $10 \equiv 3$. Computing successive powers, the first power of $3$ that is $\equiv 1$ is $3^{6}$ (it divides $6$, as Fermat's little theorem predicts). Since $27 = 6 \cdot 4 + 3$, we get $10^{27} = (10^{6})^{4} \cdot 10^{3} \equiv 1^{4} \cdot 3^{3} \equiv 6 \pmod{7}$, where $3^{3} \equiv 6$ is a short computation.
-/
