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
title: "Totients of prime multiples and prime powers"
difficulty: 2
tags: number-theory totient
---

# Intro
Stated for natural $n$ (Mathlib's totient is defined on $\mathbb{N}$). The first part may be quoted from Mathlib; the work is the deduction.
-/

open Nat

/-- Let $p > 0$ be prime. If $p \mid n$ then $\varphi(pn) = p\,\varphi(n)$; and $\varphi(p^k) = p^k - p^{k-1}$ for all $k \geq 1$. (Book, Exercise 7.3.28) -/
theorem book3_totient_prime_power (p n : ℕ) (hp : p.Prime) :
    (p ∣ n → φ (p * n) = p * φ n) ∧ ∀ k ≥ 1, φ (p ^ k) = p ^ k - p ^ (k - 1) := by
  hint (hidden := true) "The first part is `Nat.totient_mul_of_prime_of_dvd`. For the second, induct on $k \\geq 1$: $\\varphi(p) = p - 1$, and $\\varphi(p^{k+1}) = \\varphi(p \\cdot p^k) = p\\,\\varphi(p^k)$ since $p \\mid p^k$."
  hint (hidden := true) "Use `Nat.le_induction`; in the step write `k = j + 1`, then `pow_succ'`, the first part, the hypothesis, `Nat.mul_sub` and `← pow_succ'`."
  hint (hidden := true) "Try `refine ⟨fun h => Nat.totient_mul_of_prime_of_dvd hp h, ?_⟩`."
  refine ⟨fun h => Nat.totient_mul_of_prime_of_dvd hp h, ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp [Nat.totient_prime hp]
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ' p (j + 1), Nat.totient_mul_of_prime_of_dvd hp (dvd_pow_self p (by omega)), ih,
      Nat.mul_sub, ← pow_succ', ← pow_succ']
    rfl

/-!
# On paper
First part: write $n = pm$. An integer $x$ is coprime to $pn$ iff it is coprime to $n$, since $p \mid n$. Splitting
$\{1, \dots, pn\}$ into $p$ blocks of length $n$, each block has $\varphi(n)$ such $x$ (coprimality to $n$ depends only on
$x \bmod n$). So $\varphi(pn) = p\,\varphi(n)$. Second part, by induction on $k \geq 1$: $\varphi(p) = p - 1 = p^1 - p^0$.
If $\varphi(p^k) = p^k - p^{k-1}$, then as $p \mid p^k$, $\varphi(p^{k+1}) = p\,\varphi(p^k) = p^{k+1} - p^k$.
-/
