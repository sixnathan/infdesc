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
id: gym-number-theory.ten-pow-mod-nine
title: "Powers of ten modulo nine"
difficulty: 1
tags: modular
needs: modular
---
-/

/-- For every $n \in \mathbb{N}$, $10^n \equiv 1 \pmod 9$. -/
theorem gym_nt_ten_pow_mod_nine (n : ℕ) : (10 : ℤ) ^ n ≡ 1 [ZMOD 9] := by
  hint (hidden := true) "$10 \\equiv 1 \\pmod 9$, and congruences may be raised to powers."
  hint (hidden := true) "Try `have h : (10 : ℤ) ≡ 1 [ZMOD 9] := by rw [Int.modEq_iff_dvd]; use -1; norm_num`."
  have h : (10 : ℤ) ≡ 1 [ZMOD 9] := by
    rw [Int.modEq_iff_dvd]
    use -1
    norm_num
  calc (10 : ℤ) ^ n ≡ 1 ^ n [ZMOD 9] := h.pow n
    _ = 1 := one_pow n

/-!
# On paper
$9 \mid 1 - 10$, so $10 \equiv 1 \pmod 9$. Congruences are preserved by multiplication, hence by
powers: $10^n \equiv 1^n = 1 \pmod 9$. (This is why a number and its digit sum leave the same
remainder modulo $9$.)
-/
