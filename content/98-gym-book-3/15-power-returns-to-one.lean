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
tags: units modular number-theory
needs: modular
goal_form: intro h
---
-/

open scoped Nat

/-- Let $n \geq 1$ be a modulus and $a \in \mathbb{N}$ with $a \perp n$. Then $a^k \equiv 1 \pmod n$ for some $k \geq 1$. (Book, Exercise 7.3.18, for natural $a$) -/
theorem book3_power_returns_to_one (n a : ℕ) [NeZero n] :
    Nat.Coprime a n → ∃ k ≥ 1, (a : ℤ) ^ k ≡ 1 [ZMOD n] := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Facts not met in the story: `NeZero.pos n : 0 < n` and `Nat.totient_pos : 0 < φ n ↔ 0 < n`."
  hint (hidden := true) "Take $k = \\varphi(n)$. The unit `ZMod.unitOfCoprime a h` and `units_pow_totient` give $a^{\\varphi(n)} = 1$ in `ZMod n`, as in Euler's theorem."
  hint (hidden := true) "Try `refine ⟨φ n, Nat.totient_pos.mpr (NeZero.pos n), ?_⟩`."
  refine ⟨φ n, Nat.totient_pos.mpr (NeZero.pos n), ?_⟩
  hint (hidden := true) "Try `rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_natCast, Int.cast_one]`."
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_natCast, Int.cast_one]
  hint (hidden := true) "Try `have h1 := congrArg Units.val (units_pow_totient n (ZMod.unitOfCoprime a h))`."
  have h1 := congrArg Units.val (units_pow_totient n (ZMod.unitOfCoprime a h))
  hint (hidden := true) "Try `rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h1`, then `exact h1`."
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h1
  exact h1

/-!
# On paper
Consider $a^0, a^1, \dots, a^n$ modulo $n$: $n + 1$ powers, $n$ possible remainders, so by pigeonhole
$a^i \equiv a^j \pmod n$ for some $i < j$. Since $a \perp n$, $a$ has an inverse $u$ modulo $n$; multiplying by $u^i$
gives $1 \equiv a^{j - i} \pmod n$, and $k = j - i \geq 1$. (The Lean proof takes $k = \varphi(n) \geq 1$ instead,
by Euler's theorem.)
-/
