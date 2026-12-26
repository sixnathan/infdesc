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
id: gym-number-theory.two-pow-ne-three-pow
title: "Powers of two and three"
difficulty: 2
tags: primes diophantine irrationality
needs: primes
goal_form: intro hb
---
-/

/-- For $a, b \in \mathbb{N}$ with $b > 0$, $2^a \ne 3^b$. (So $\log_2 3$ is irrational.) -/
theorem gym_nt_two_pow_ne_three_pow (a b : ℕ) :
    0 < b → 2 ^ a ≠ 3 ^ b := by
  hint (hidden := true) "Try `intro hb`."
  intro hb
  hint (hidden := true) "If $a = 0$ the left side is $1 < 3 \\le 3^b$. If $a > 0$ the left side is even and the right side is odd."
  hint (hidden := true) "For $a > 0$: `2 ∣ 3 ^ b`, so `Nat.prime_two.dvd_of_dvd_pow` gives `2 ∣ 3`."
  hint (hidden := true) "Try `intro h`, then `rcases Nat.eq_zero_or_pos a with rfl | ha`."
  intro h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : 3 ≤ 3 ^ b := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    rw [pow_zero] at h
    omega
  · have h2 : 2 ∣ 3 ^ b := by
      rw [← h]
      exact dvd_pow_self 2 ha.ne'
    have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2
    omega

/-!
# On paper
If $a = 0$ then $2^a = 1$, while $3^b \ge 3$ since $b \ge 1$. If $a > 0$ then $2 \mid 2^a = 3^b$, and since
$2$ is prime, Euclid's lemma gives $2 \mid 3$, which is false. Consequently $\log_2 3 = b/a$ with
positive integers is impossible: it would give $2^b = 3^a$.
-/
