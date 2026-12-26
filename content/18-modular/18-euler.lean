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
goal_form: intro h
---

# Intro

**Euler's theorem.** If `a` is coprime to `n`, then `a ^ φ(n) ≡ 1 (mod n)`. What remains is to
translate `units_pow_totient` out of `ZMod n`. For `h : Nat.Coprime a n`,
`ZMod.unitOfCoprime a h : (ZMod n)ˣ` is `a` as a unit. The translations:

```
ZMod.intCast_eq_intCast_iff                    -- congruence is equality in ZMod n
Int.cast_pow, Int.cast_natCast, Int.cast_one   -- move casts inwards
ZMod.coe_unitOfCoprime a h : (ZMod.unitOfCoprime a h : ZMod n) = a
congrArg Units.val h1 : ↑(u ^ k) = ↑1          -- for h1 : u ^ k = 1
Units.val_pow_eq_pow_val : ↑(u ^ k) = ↑u ^ k
Units.val_one : ↑(1 : Mˣ) = 1
```
-/

open scoped Nat

/-- Euler's theorem: if $a \perp n$, then $a^{\varphi(n)} \equiv 1 \pmod n$. -/
theorem modular_euler (n a : ℕ) [NeZero n] :
    Nat.Coprime a n → (a : ℤ) ^ φ n ≡ 1 [ZMOD n] := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Move the goal to `ZMod n`."
  hint (hidden := true) "Try `rw [← ZMod.intCast_eq_intCast_iff]`."
  rw [← ZMod.intCast_eq_intCast_iff]
  hint "Tidy the casts."
  hint (hidden := true) "Try `rw [Int.cast_pow, Int.cast_natCast, Int.cast_one]`."
  rw [Int.cast_pow, Int.cast_natCast, Int.cast_one]
  hint "Which unit of `ZMod n` has value `a`?"
  hint (hidden := true) "Apply `units_pow_totient` to `ZMod.unitOfCoprime a h`, then take values."
  hint (hidden := true) "Try `have h1 := congrArg Units.val (units_pow_totient n (ZMod.unitOfCoprime a h))`."
  have h1 := congrArg Units.val (units_pow_totient n (ZMod.unitOfCoprime a h))
  hint "Clean up `h1`."
  hint (hidden := true) "Try `rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h1`, then `exact h1`."
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h1
  exact h1

/-!
# Conclusion

The book's Theorem 7.3.32. For a prime `p`, `φ(p) = p - 1` gives Fermat back. And `φ(100) = 40`
makes `3 ^ 79` the inverse of `3` modulo `100`, so it ends in `67`.

# On paper

Since $\gcd(a, n) = 1$, the class $[a]$ has an inverse modulo $n$, so it is a unit. By the
previous level, $[a]^{\varphi(n)} = [1]$ in $\mathbb{Z}/n\mathbb{Z}$. Since classes multiply
through representatives, $[a]^{\varphi(n)} = [a^{\varphi(n)}]$, so $[a^{\varphi(n)}] = [1]$, that
is, $a^{\varphi(n)} \equiv 1$ (mod $n$).
-/
