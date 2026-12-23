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
title: A 27th power modulo 7
difficulty: 1
tags: number-theory congruences
---
-/

/-- If $a \equiv 10 \pmod{7}$, then $a^{27} \equiv 6 \pmod{7}$. -/
theorem drill_pow_10_27_mod_7 (a : ℕ) (ha : a ≡ 10 [MOD 7]) : a ^ 27 ≡ 6 [MOD 7] := by
  hint (hidden := true) "Reduce first: $10 \\equiv 3$. Which power of $3$ is $1$ modulo $7$?"
  have h3 : a ≡ 3 [MOD 7] := ha.trans (by decide)
  hint (hidden := true) "Raise `h3` to that power with `Nat.ModEq.pow`, then compute the small remainder."
  have h6 : a ^ 6 ≡ 1 [MOD 7] := (h3.pow 6).trans (by decide)
  hint (hidden := true) "$27 = 6 \\cdot 4 + 3$: write $a^{27}$ as $(a^6)^4 \\cdot a^3$ in a `calc`."
  calc a ^ 27 = (a ^ 6) ^ 4 * a ^ 3 := by ring
    _ ≡ 1 ^ 4 * 3 ^ 3 [MOD 7] := (h6.pow 4).mul (h3.pow 3)
    _ ≡ 6 [MOD 7] := by decide

/-!
# On paper
Work modulo $7$. First $a \equiv 10 \equiv 3$. Computing successive powers, the first power of $3$ that is $\equiv 1$ is $3^{6}$ (it divides $6$, as Fermat's little theorem predicts), so $a^6 \equiv 1$. Since $27 = 6 \cdot 4 + 3$, we get $a^{27} = (a^{6})^{4} \cdot a^{3} \equiv 1^{4} \cdot 3^{3} = 27 \equiv 6 \pmod{7}$.
-/
