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
title: A 25th power modulo 5
difficulty: 1
tags: congruences fermat number-theory
needs: modular
goal_form: intro ha
---
-/

/-- If $a \equiv 13 \pmod{5}$, then $a^{25} \equiv 3 \pmod{5}$. -/
theorem drill_pow_13_25_mod_5 (a : ℕ) :
    a ≡ 13 [MOD 5] → a ^ 25 ≡ 3 [MOD 5] := by
  hint (hidden := true) "Try `intro ha`."
  intro ha
  hint (hidden := true) "Reduce first: $13 \\equiv 3$. Which power of $3$ is $1$ modulo $5$?"
  have h3 : a ≡ 3 [MOD 5] := ha.trans (by decide)
  hint (hidden := true) "Raise `h3` to that power with `Nat.ModEq.pow`, then compute the small remainder."
  have h4 : a ^ 4 ≡ 1 [MOD 5] := (h3.pow 4).trans (by decide)
  hint (hidden := true) "$25 = 4 \\cdot 6 + 1$: write $a^{25}$ as $(a^4)^6 \\cdot a$ in a `calc`."
  calc a ^ 25 = (a ^ 4) ^ 6 * a := by ring
    _ ≡ 1 ^ 6 * 3 [MOD 5] := (h4.pow 6).mul h3
    _ = 3 := by norm_num

/-!
# On paper
Work modulo $5$. First $a \equiv 13 \equiv 3$. Computing successive powers, the first power of $3$ that is $\equiv 1$ is $3^{4} = 81$, so $a^4 \equiv 1$. Since $25 = 4 \cdot 6 + 1$, we get $a^{25} = (a^{4})^{6} \cdot a \equiv 1^{6} \cdot 3 = 3 \pmod{5}$.
-/
