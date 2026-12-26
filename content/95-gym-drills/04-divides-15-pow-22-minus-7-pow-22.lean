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
title: Even powers modulo 22
difficulty: 2
tags: congruences divisibility number-theory
needs: modular
goal_form: intro ha hb
---
-/

/-- If $a \equiv 15$ and $b \equiv 7 \pmod{22}$, then $22 \mid a^{22} - b^{22}$. -/
theorem drill_divides_15_pow_22_minus_7_pow_22 (a b : ℤ) :
    a ≡ 15 [ZMOD 22] → b ≡ 7 [ZMOD 22] → 22 ∣ a ^ 22 - b ^ 22 := by
  hint (hidden := true) "Try `intro ha hb`."
  intro ha hb
  hint (hidden := true) "$15 \\equiv -7 \\pmod{22}$. Show $a \\equiv -b$ first (`Int.ModEq.neg` negates a congruence)."
  have h : a ≡ -b [ZMOD 22] := ha.trans ((by decide : (15 : ℤ) ≡ -7 [ZMOD 22]).trans hb.neg.symm)
  hint (hidden := true) "Raise it to the 22nd power. The exponent is even, so $(-b)^{22} = b^{22}$."
  have h22 : a ^ 22 ≡ b ^ 22 [ZMOD 22] := by
    have e : (-b) ^ 22 = b ^ 22 := by ring
    rw [← e]
    exact h.pow 22
  exact h22.symm.dvd

/-!
# On paper
We have $a \equiv 15 \equiv -7 \equiv -b \pmod{22}$ since $22 = 15 + 7$. The exponent $22$ is even, so $a^{22} \equiv (-b)^{22} = b^{22} \pmod{22}$. Hence $22$ divides $a^{22} - b^{22}$.
-/
