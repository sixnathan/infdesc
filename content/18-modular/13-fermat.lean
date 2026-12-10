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
id: modular.fermat
title: Fermat's little theorem
new_theorems: Nat.cast_succ Nat.cast_zero zero_pow one_pow Nat.Prime.ne_zero
provides: true
blocked_theorems: Int.ModEq.pow_prime_eq_self ZMod.pow_card FiniteField.pow_card ZMod.pow_card_sub_one_eq_one ZMod.pow_card_sub_one Int.ModEq.pow_card_sub_one_eq_one Nat.ModEq.pow_card_sub_one_eq_one
---

# Intro

**Fermat's little theorem.** If `p` is prime, then `a ^ p ≡ a (mod p)` for every integer `a`.
As in the book, you prove it for `a ≥ 0` (a negative `a` can be replaced by its remainder
modulo `p`).

New facts about casts and powers:

* `Nat.cast_succ n : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1` and `Nat.cast_zero : ((0 : ℕ) : ℤ) = 0`;
* `zero_pow : n ≠ 0 → 0 ^ n = 0` and `one_pow n : 1 ^ n = 1`;
* `Nat.Prime.ne_zero`: a prime is not `0`, so `hp.ne_zero : p ≠ 0`.
-/

/-- Fermat: if $p$ is prime, then $a^p \equiv a \pmod p$ for every $a \in \mathbb{N}$. -/
theorem fermat_little (p : ℕ) (hp : Nat.Prime p) (a : ℕ) : (a : ℤ) ^ p ≡ a [ZMOD p] := by
  hint "Prove it for `0`, then pass from `a` to `a + 1`."
  hint (hidden := true) "Use induction on `a`: `induction a with | zero => … | succ a ih => …`."
  induction a with
  | zero =>
    hint "Both sides should be `0`."
    hint (hidden := true) "Turn `↑0` into `0` with `Nat.cast_zero`; then `zero_pow` needs `p ≠ 0`,
    which is `hp.ne_zero`."
    hint (hidden := true) "Try `rw [Nat.cast_zero, zero_pow hp.ne_zero]`."
    rw [Nat.cast_zero, zero_pow hp.ne_zero]
  | succ a ih =>
    hint "The step is the freshman's dream with `b = 1`. First tidy the cast `↑(a + 1)`."
    hint (hidden := true) "Try `rw [Nat.cast_succ]`."
    rw [Nat.cast_succ]
    hint "Now chain `(a + 1) ^ p ≡ a ^ p + 1 ^ p = a ^ p + 1 ≡ a + 1` in a `calc`."
    hint (hidden := true) "The steps are `freshmans_dream p hp a 1`, `by rw [one_pow]` and
    `ih.add_right 1`."
    hint (hidden := true) "```
calc ((a : ℤ) + 1) ^ p ≡ (a : ℤ) ^ p + 1 ^ p [ZMOD p] := freshmans_dream p hp a 1
  _ = (a : ℤ) ^ p + 1 := by rw [one_pow]
  _ ≡ (a : ℤ) + 1 [ZMOD p] := ih.add_right 1
```"
    calc ((a : ℤ) + 1) ^ p ≡ (a : ℤ) ^ p + 1 ^ p [ZMOD p] := freshmans_dream p hp a 1
      _ = (a : ℤ) ^ p + 1 := by rw [one_pow]
      _ ≡ (a : ℤ) + 1 [ZMOD p] := ih.add_right 1

/-!
# Conclusion

This is the book's Theorem 7.3.22, now in your inventory as `fermat_little`. For example
`2 ^ 7 = 128 = 18 * 7 + 2 ≡ 2 (mod 7)`.
-/
