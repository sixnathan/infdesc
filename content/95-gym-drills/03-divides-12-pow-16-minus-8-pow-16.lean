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
title: Sixteenth powers modulo 4
difficulty: 1
tags: congruences divisibility number-theory
needs: modular
goal_form: intro ha hb
---
-/

/-- If $a \equiv 12$ and $b \equiv 8 \pmod{4}$, then $4 \mid a^{16} - b^{16}$. -/
theorem drill_divides_12_pow_16_minus_8_pow_16 (a b : ℤ) :
    a ≡ 12 [ZMOD 4] → b ≡ 8 [ZMOD 4] → 4 ∣ a ^ 16 - b ^ 16 := by
  hint (hidden := true) "Try `intro ha hb`."
  intro ha hb
  hint (hidden := true) "Show first that $a \\equiv b \\pmod 4$: chain `ha`, a small computation, and `hb` backwards."
  have h : a ≡ b [ZMOD 4] := ha.trans ((by decide : (12 : ℤ) ≡ 8 [ZMOD 4]).trans hb.symm)
  hint (hidden := true) "Congruences can be raised to powers (`Int.ModEq.pow`), and `Int.ModEq.dvd` turns $x \\equiv y$ into $n \\mid y - x$."
  exact (h.pow 16).symm.dvd

/-!
# On paper
Since $a \equiv 12 \equiv 8 \equiv b \pmod{4}$ (as $4 \mid 12 - 8$), and congruences may be multiplied, so raised to powers, $a^{16} \equiv b^{16} \pmod{4}$. That is, $4$ divides $a^{16} - b^{16}$.
-/
