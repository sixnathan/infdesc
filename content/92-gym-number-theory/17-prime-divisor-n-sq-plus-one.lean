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
id: gym-number-theory.prime-divisor-n-sq-plus-one
title: "Prime divisors of n² + 1"
difficulty: 3
tags: fermat primes modular
needs: modular finite-sets
goal_form: intro hp h
---
-/

/-- If a prime $p$ divides $n^2 + 1$, then $p \not\equiv 3 \pmod 4$. -/
theorem gym_nt_prime_divisor_sq_add_one (p n : ℕ) :
    p.Prime → p ∣ n ^ 2 + 1 → p % 4 ≠ 3 := by
  hint (hidden := true) "Try `intro hp h`."
  intro hp h
  hint (hidden := true) "Work in $\\mathbb{Z}/p$: $n^2 = -1$, so $n \\neq 0$. If $p = 4k + 3$, then $n^p = (n^2)^{2k+1} n = -n$, but Fermat says $n^p = n$. So $2n = 0$, hence $p \\mid 2$."
  hint (hidden := true) "`ZMod.natCast_eq_zero_iff` moves `p ∣ m` into `ZMod p`; `ZMod.intCast_eq_intCast_iff` does the same for `fermat_little`. `Fact.mk hp` makes `ZMod p` a field."
  hint (hidden := true) "Try `intro h3`, then `have := Fact.mk hp`."
  intro h3
  have := Fact.mk hp
  have hn : (n : ZMod p) ^ 2 = -1 := by
    have : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have hn0 : (n : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at hn
    norm_num at hn
  have hfl : (n : ZMod p) ^ p = n := by
    have := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (fermat_little p hp n)
    push_cast at this
    exact this
  have hp1 : p = 2 * (2 * (p / 4) + 1) + 1 := by omega
  have e : ((n : ZMod p) ^ 2) ^ (2 * (p / 4) + 1) * n = (n : ZMod p) ^ p := by
    rw [← pow_mul, ← pow_succ, ← hp1]
  rw [← e, hn, pow_succ, pow_mul] at hfl
  norm_num at hfl
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    have : -(n : ZMod p) - n = 0 := by rw [hfl]; ring
    have : (2 : ZMod p) * n = 0 := by rw [← neg_eq_zero, ← this]; ring
    push_cast
    exact (mul_eq_zero.mp this).resolve_right hn0
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-!
# On paper
Suppose $p = 4k + 3$ divides $n^2 + 1$, so $n^2 \equiv -1 \pmod p$. Then $p \nmid n$, else $p \mid 1$. By Fermat
$n^p \equiv n$. But $n^p = (n^2)^{2k+1} n \equiv (-1)^{2k+1} n = -n$. So $n \equiv -n$, i.e. $p \mid 2n$; as
$p \nmid n$, Euclid's lemma gives $p \mid 2$, so $p = 2$, contradicting $p \equiv 3 \pmod 4$.
-/
