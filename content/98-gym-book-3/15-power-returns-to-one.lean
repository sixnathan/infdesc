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
id: gym-book-3.power-returns-to-one
title: "Some power is 1 modulo n"
difficulty: 2
tags: number-theory modular units
---

# Intro
The modulus is a positive natural number $n$; "$a \perp n$" is `Int.gcd a n = 1`. The story's `units_pow_totient` may be used.
-/

/-- Let $n$ be a modulus and $a \in \mathbb{Z}$ with $a \perp n$. Then $a^k \equiv 1 \pmod n$ for some $k \geq 1$. (Book, Exercise 7.3.18) -/
theorem book3_power_returns_to_one (n : ℕ) (hn : 0 < n) (a : ℤ) (h : Int.gcd a n = 1) :
    ∃ k ≥ 1, a ^ k ≡ 1 [ZMOD n] := by
  hint (hidden := true) "Bézout gives $au + nv = 1$, so $a$ is a unit in $\\mathbb{Z}/n$. Every unit $u$ satisfies $u^{\\varphi(n)} = 1$, and $\\varphi(n) \\geq 1$."
  hint (hidden := true) "`Int.gcd_eq_gcd_ab a n` is Bézout. Build the unit `⟨(a : ZMod n), (a.gcdA n : ZMod n), hu, _⟩`, apply `units_pow_totient`, and come back with `ZMod.intCast_eq_intCast_iff`; `Nat.totient_pos` gives `k ≥ 1`."
  hint (hidden := true) "Try `have : NeZero n := ⟨by omega⟩`."
  have : NeZero n := ⟨by omega⟩
  have hb := Int.gcd_eq_gcd_ab a n
  rw [h] at hb
  have hu : (a : ZMod n) * (a.gcdA n : ZMod n) = 1 := by
    have : ((1 : ℤ) : ZMod n) = ((a * a.gcdA n + (n : ℤ) * a.gcdB n : ℤ) : ZMod n) := by
      rw [← hb]
      rfl
    push_cast at this
    rw [ZMod.natCast_self, zero_mul, add_zero] at this
    exact this.symm
  refine ⟨Nat.totient n, Nat.totient_pos.mpr hn, ?_⟩
  have e := congrArg Units.val
    (units_pow_totient n ⟨(a : ZMod n), (a.gcdA n : ZMod n), hu, by rw [mul_comm]; exact hu⟩)
  rw [Units.val_pow_eq_pow_val, Units.val_one] at e
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact e

/-!
# On paper
Consider $a^0, a^1, \dots, a^n$ modulo $n$: $n + 1$ powers, $n$ possible remainders, so by pigeonhole
$a^i \equiv a^j \pmod n$ for some $i < j$. Since $a \perp n$, $a$ has an inverse $u$ modulo $n$; multiplying by $u^i$
gives $1 \equiv a^{j - i} \pmod n$, and $k = j - i \geq 1$. (The Lean proof takes $k = \varphi(n)$ instead, using
that units modulo $n$ satisfy $u^{\varphi(n)} = 1$.)
-/
