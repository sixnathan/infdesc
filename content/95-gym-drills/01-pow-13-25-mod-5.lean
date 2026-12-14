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
id: gym-drills.pow-13-25-mod-5
title: 13 to the power 25 modulo 5
difficulty: 1
tags: number-theory congruences
---
-/

/-- $13^{25} \equiv 3 \pmod{5}$. -/
theorem drill_pow_13_25_mod_5 : 13 ^ 25 ≡ 3 [MOD 5] := by
  hint (hidden := true) "Find the first power of 3 that is 1 modulo 5, then split the exponent."
  hint (hidden := true) "Lean can evaluate the remainder of a concrete power directly."
  hint (hidden := true) "Try `decide`."
  decide

/-!
# On paper
Work modulo $5$. First $13 \equiv 3$. Computing successive powers, the first power of $3$ that is $\equiv 1$ is $3^{4}$ (it divides $4$, as Fermat's little theorem predicts). Since $25 = 4 \cdot 6 + 1$, we get $13^{25} = (13^{4})^{6} \cdot 13^{1} \equiv 1^{6} \cdot 3^{1} \equiv 3 \pmod{5}$, where $3^{1} \equiv 3$ is a short computation.
-/
