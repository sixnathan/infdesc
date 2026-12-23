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
title: A 150th power modulo 23
difficulty: 2
tags: number-theory congruences
---
-/

/-- If $a \equiv 42 \pmod{23}$, then $a^{150} \equiv 8 \pmod{23}$. -/
theorem drill_pow_42_150_mod_23 (a : ℕ) (ha : a ≡ 42 [MOD 23]) : a ^ 150 ≡ 8 [MOD 23] := by
  hint (hidden := true) "Reduce first: $42 \\equiv 19$. Which power of $19$ is $1$ modulo $23$?"
  have h19 : a ≡ 19 [MOD 23] := ha.trans (by decide)
  hint (hidden := true) "Raise `h19` to that power with `Nat.ModEq.pow`, then compute the remainder."
  have h22 : a ^ 22 ≡ 1 [MOD 23] := (h19.pow 22).trans (by decide)
  hint (hidden := true) "$150 = 22 \\cdot 6 + 18$: write $a^{150}$ as $(a^{22})^6 \\cdot a^{18}$ in a `calc`."
  calc a ^ 150 = (a ^ 22) ^ 6 * a ^ 18 := by ring
    _ ≡ 1 ^ 6 * 19 ^ 18 [MOD 23] := (h22.pow 6).mul (h19.pow 18)
    _ ≡ 8 [MOD 23] := by decide

/-!
# On paper
Work modulo $23$. First $a \equiv 42 \equiv 19$. Computing successive powers, the first power of $19$ that is $\equiv 1$ is $19^{22}$ (it divides $22$, as Fermat's little theorem predicts), so $a^{22} \equiv 1$. Since $150 = 22 \cdot 6 + 18$, we get $a^{150} = (a^{22})^{6} \cdot a^{18} \equiv 1^{6} \cdot 19^{18} \equiv 8 \pmod{23}$, where $19^{18} \equiv 8$ is a short computation.
-/
