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
id: modular.euler
title: Euler's theorem
new_definitions: ZMod.unitOfCoprime
new_theorems: ZMod.coe_unitOfCoprime Units.val_pow_eq_pow_val Units.val_one Int.cast_pow Int.cast_natCast Int.cast_one
blocked_theorems: ZMod.pow_totient pow_card_eq_one pow_card_eq_one' Nat.ModEq.pow_totient
---

# Intro

**Euler's theorem.** If `a` is coprime to `n`, then `a ^ φ(n) ≡ 1 (mod n)`.

Useful translations between `ℤ` and `ZMod n`:

* Congruence modulo `n` is equality in `ZMod n` (`ZMod.intCast_eq_intCast_iff`). Casts move
  inwards with `Int.cast_pow`, `Int.cast_natCast` and `Int.cast_one`.
* A natural number `a` coprime to `n` gives a unit `ZMod.unitOfCoprime a h : (ZMod n)ˣ`,
  whose value is `a` itself: `ZMod.coe_unitOfCoprime a h : (ZMod.unitOfCoprime a h : ZMod n) = a`.
* An equation `h1 : u ^ k = 1` between units gives one between their values with
  `congrArg Units.val h1 : ↑(u ^ k) = ↑1`. Then `Units.val_pow_eq_pow_val : ↑(u ^ k) = ↑u ^ k`
  and `Units.val_one : ↑(1 : Mˣ) = 1` clean it up.
-/

open scoped Nat

/-- Euler's theorem: if $a \perp n$, then $a^{\varphi(n)} \equiv 1 \pmod n$. -/
theorem modular_euler (n a : ℕ) [NeZero n] (h : Nat.Coprime a n) :
    (a : ℤ) ^ φ n ≡ 1 [ZMOD n] := by
  hint "You proved this in `ZMod n` as `units_pow_totient`; what is left is translation. Move
  the goal to `ZMod n`."
  hint (hidden := true) "Try `rw [← ZMod.intCast_eq_intCast_iff]`."
  rw [← ZMod.intCast_eq_intCast_iff]
  hint "Tidy the casts."
  hint (hidden := true) "Try `rw [Int.cast_pow, Int.cast_natCast, Int.cast_one]`."
  rw [Int.cast_pow, Int.cast_natCast, Int.cast_one]
  hint "Which unit of `ZMod n` has value `a`?"
  hint (hidden := true) "Apply `units_pow_totient` to the unit `ZMod.unitOfCoprime a h`, and take
  values with `congrArg Units.val`."
  hint (hidden := true) "`have h1 := congrArg Units.val (units_pow_totient n (ZMod.unitOfCoprime a h))`."
  have h1 := congrArg Units.val (units_pow_totient n (ZMod.unitOfCoprime a h))
  hint "Clean up `h1`."
  hint (hidden := true) "`rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h1`,
  then `exact h1`."
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h1
  exact h1

/-!
# Conclusion

This is the book's Theorem 7.3.32. For a prime `p`, `φ(p) = p - 1` and you get Fermat's
little theorem back. Examples: `φ(6) = 2` and `5 ^ 2 = 25 ≡ 1 (mod 6)`. And `φ(100) = 40`, so
`3 ^ 80 ≡ 1 (mod 100)`: then `3 ^ 79` is the inverse of `3` modulo `100`, which is `67`
(`3 * 67 = 201`). So `3 ^ 79` ends in `67` (the book's Exercise 7.3.34).
-/
