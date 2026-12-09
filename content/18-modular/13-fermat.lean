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

The book proves it for `a ≥ 0` by induction on `a` (a negative `a` can be replaced by its
remainder modulo `p`). The step is the freshman's dream with `b = 1`:

`(a + 1) ^ p ≡ a ^ p + 1 ^ p = a ^ p + 1 ≡ a + 1`.

Casts again: after induction the goal mentions `↑(a + 1)`; `Nat.cast_succ` rewrites it to
`↑a + 1`, and `Nat.cast_zero` turns `↑0` into `0`. For the base case, `zero_pow` needs
`p ≠ 0`, which is `hp.ne_zero`.
-/

/-- Fermat: if $p$ is prime, then $a^p \equiv a \pmod p$ for every $a \in \mathbb{N}$. -/
theorem fermat_little (p : ℕ) (hp : Nat.Prime p) (a : ℕ) : (a : ℤ) ^ p ≡ a [ZMOD p] := by
  hint "Induction on `a`."
  induction a with
  | zero =>
    hint "Turn `↑0` into `0`, then `0 ^ p = 0` because `p ≠ 0`."
    hint (hidden := true) "`rw [Nat.cast_zero, zero_pow hp.ne_zero]`."
    rw [Nat.cast_zero, zero_pow hp.ne_zero]
  | succ a ih =>
    hint "First `rw [Nat.cast_succ]`, then follow the chain in a `calc`."
    rw [Nat.cast_succ]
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
