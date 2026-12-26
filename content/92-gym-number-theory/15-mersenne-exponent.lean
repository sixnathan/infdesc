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
id: gym-number-theory.mersenne-exponent
title: "Mersenne exponents"
difficulty: 3
tags: primes divisibility
needs: primes strong-induction
goal_form: intro hdvd n h
---
-/

/-- Using that $x - 1 \mid x^k - 1$ for all $x, k \in \mathbb{N}$: if $2^n - 1$ is prime, then $n$ is prime. -/
theorem gym_nt_mersenne_exponent :
    (∀ x k : ℕ, x - 1 ∣ x ^ k - 1) → ∀ n : ℕ, (2 ^ n - 1).Prime → n.Prime := by
  hint (hidden := true) "Try `intro hdvd n h`."
  intro hdvd n h
  hint (hidden := true) "If $n = mk$ then $2^m - 1 \\mid (2^m)^k - 1 = 2^n - 1$. Primality of $2^n - 1$ forces $2^m - 1 = 1$ or $2^m - 1 = 2^n - 1$, i.e. $m = 1$ or $m = n$. Separately, $n = 0, 1$ make $2^n - 1$ too small."
  hint (hidden := true) "`pow_mul : a ^ (m * n) = (a ^ m) ^ n` rewrites `2 ^ (m * k)`. To compare powers: `Nat.pow_lt_pow_right : 1 < a → m < n → a ^ m < a ^ n` and `Nat.pow_le_pow_right : 0 < a → m ≤ n → a ^ m ≤ a ^ n`."
  hint (hidden := true) "Try `rw [Nat.prime_def_lt]`."
  rw [Nat.prime_def_lt]
  have h2 := h.two_le
  constructor
  · by_contra hn
    interval_cases n <;> norm_num at h2
  · intro m hmn hm
    obtain ⟨k, rfl⟩ := hm
    have hd : 2 ^ m - 1 ∣ 2 ^ (m * k) - 1 := by
      rw [pow_mul]
      exact hdvd (2 ^ m) k
    rcases h.eq_one_or_self_of_dvd _ hd with h1 | h1
    · by_cases hm2 : m < 2
      · interval_cases m
        · simp at hmn
        · rfl
      · have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    · have : 2 ^ m < 2 ^ (m * k) := Nat.pow_lt_pow_right (by norm_num) hmn
      have : 0 < 2 ^ m := by positivity
      omega

/-!
# On paper
First $n \ge 2$, since $2^0 - 1 = 0$ and $2^1 - 1 = 1$ are not prime. Let $m < n$ divide $n$, say $n = mk$.
Taking $x = 2^m$ in $x - 1 \mid x^k - 1$ gives $2^m - 1 \mid 2^n - 1$. Since $2^n - 1$ is
prime, $2^m - 1$ is $1$ or $2^n - 1$. The latter is impossible because $m < n$ gives $2^m < 2^n$. So
$2^m = 2$, $m = 1$ ($m = 0$ would force $n = 0$). Thus $n$'s only divisors below $n$ are $1$: $n$ is prime.
-/
