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
id: gym-drills.pow-51-179-mod-23
title: A 179th power modulo 23
difficulty: 2
tags: congruences fermat number-theory
needs: modular
goal_form: intro ha
---
-/

/-- If $a \equiv 51 \pmod{23}$, then $a^{179} \equiv 10 \pmod{23}$. -/
theorem drill_pow_51_179_mod_23 (a : ℕ) :
    a ≡ 51 [MOD 23] → a ^ 179 ≡ 10 [MOD 23] := by
  hint (hidden := true) "Try `intro ha`."
  intro ha
  hint (hidden := true) "Reduce first: $51 \\equiv 5$. Which power of $5$ is $1$ modulo $23$?"
  have h5 : a ≡ 5 [MOD 23] := ha.trans (by decide)
  hint (hidden := true) "Raise `h5` to that power with `Nat.ModEq.pow`, then compute the remainder."
  have h22 : a ^ 22 ≡ 1 [MOD 23] := (h5.pow 22).trans (by decide)
  hint (hidden := true) "$179 = 22 \\cdot 8 + 3$: write $a^{179}$ as $(a^{22})^8 \\cdot a^3$ in a `calc`."
  calc a ^ 179 = (a ^ 22) ^ 8 * a ^ 3 := by ring
    _ ≡ 1 ^ 8 * 5 ^ 3 [MOD 23] := (h22.pow 8).mul (h5.pow 3)
    _ ≡ 10 [MOD 23] := by decide

/-!
# On paper
Work modulo $23$. First $a \equiv 51 \equiv 5$. Computing successive powers, the first power of $5$ that is $\equiv 1$ is $5^{22}$ (it divides $22$, as Fermat's little theorem predicts), so $a^{22} \equiv 1$. Since $179 = 22 \cdot 8 + 3$, we get $a^{179} = (a^{22})^{8} \cdot a^{3} \equiv 1^{8} \cdot 5^{3} = 125 \equiv 10 \pmod{23}$.
-/
