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
id: gym-book-3.totient-prime-power
title: "Totients of prime powers"
difficulty: 2
tags: totient number-theory induction
needs: modular induction
goal_form: intro hp mul
---
-/

open Nat

/-- Let $p > 0$ be prime, and suppose (Book, Exercise 7.3.28, first part) that $\varphi(pn) = p\,\varphi(n)$ whenever $p \mid n$. Then $\varphi(p^k) = p^k - p^{k-1}$ for all $k \geq 1$. (Book, Exercise 7.3.28) -/
theorem book3_totient_prime_power (p : ℕ) :
    p.Prime → ∀ (mul : ∀ n, p ∣ n → φ (p * n) = p * φ n), ∀ k ≥ 1, φ (p ^ k) = p ^ k - p ^ (k - 1) := by
  hint (hidden := true) "Try `intro hp mul`."
  intro hp mul
  hint (hidden := true) "Facts not met in the story: `Nat.totient_prime : p.Prime → φ p = p - 1`, `dvd_pow_self a : n ≠ 0 → a ∣ a ^ n` `Nat.mul_sub k m n : k * (m - n) = k * m - k * n` and `pow_succ' a n : a ^ (n + 1) = a * a ^ n`."
  hint (hidden := true) "Induct on $k \\geq 1$: $\\varphi(p) = p - 1$, and $\\varphi(p^{k+1}) = \\varphi(p \\cdot p^k) = p\\,\\varphi(p^k)$ since $p \\mid p^k$."
  hint (hidden := true) "Try `intro k hk`, then `induction k, hk using Nat.le_induction with`."
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    hint (hidden := true) "Try `rw [pow_one, pow_zero, Nat.totient_prime hp]`."
    rw [pow_one, pow_zero, Nat.totient_prime hp]
  | succ k hk ih =>
    hint (hidden := true) "Write $p^{k+1}$ as $p \\cdot p^k$: try `rw [pow_succ, mul_comm, mul (p ^ k) (dvd_pow_self p (by omega)), ih, Nat.mul_sub]`."
    rw [pow_succ, mul_comm, mul (p ^ k) (dvd_pow_self p (by omega)), ih, Nat.mul_sub]
    hint (hidden := true) "Write `k = j + 1`: try `obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩`."
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    hint (hidden := true) "Try `rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← pow_succ', ← pow_succ']`."
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← pow_succ', ← pow_succ']

/-!
# On paper
By induction on $k \geq 1$. For $k = 1$: $\varphi(p) = p - 1 = p^1 - p^0$.
If $\varphi(p^k) = p^k - p^{k-1}$, then as $p \mid p^k$, $\varphi(p^{k+1}) = \varphi(p \cdot p^k) = p\,\varphi(p^k) = p^{k+1} - p^k$.
-/
