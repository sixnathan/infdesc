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
id: gym-induction.fibonacci-divisibility
title: Fibonacci divisibility
difficulty: 3
tags: fibonacci divisibility
needs: strong-induction division
---

# Intro

The Fibonacci numbers: $F_0 = 0$, $F_1 = 1$, $F_{n+2} = F_n + F_{n+1}$. In Lean they are `fib`, with `fib_zero`, `fib_one` and `fib_add_two`. The addition formula $F_{m+n+1} = F_mF_n + F_{m+1}F_{n+1}$ is `fib_add`.
-/

/-- The Fibonacci numbers: `fib 0 = 0`, `fib 1 = 1`, `fib (n + 2) = fib n + fib (n + 1)`. -/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

lemma fib_zero : fib 0 = 0 := rfl

lemma fib_one : fib 1 = 1 := rfl

lemma fib_add_two (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := rfl

/-- The addition formula (the previous problem). -/
lemma fib_add (m n : ℕ) : fib (m + n + 1) = fib m * fib n + fib (m + 1) * fib (n + 1) := by
  induction n generalizing m with
  | zero =>
    show fib (m + 1) = fib m * 0 + fib (m + 1) * 1
    ring
  | succ n ih =>
    rw [show m + (n + 1) + 1 = m + 1 + n + 1 by ring, ih (m + 1), fib_add_two m, fib_add_two n]
    ring

/-- For all $m, k$, $F_m \mid F_{mk}$. -/
theorem gym_induction_fibonacci_divisibility (m k : ℕ) : fib m ∣ fib (m * k) := by
  hint (hidden := true) "Induct on $k$. Apply the addition formula to $F_{mk + m}$: both terms are multiples of $F_m$ (one by the hypothesis)."
  hint (hidden := true) "Handle $m = 0$ separately, then write $(m+1)(k+1) = (m+1)k + m + 1$ and use `fib_add`."
  hint (hidden := true) "Try `induction k with | zero => exact dvd_zero _ | succ k ih => ...`."
  induction k with
  | zero => exact dvd_zero _
  | succ k ih =>
    rcases m with _ | m
    · rw [zero_mul]
    · rw [show (m + 1) * (k + 1) = (m + 1) * k + m + 1 by ring, fib_add]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left _ _)

/-!
# On paper
By induction on $k$. For $k = 0$, $F_0 = 0$ is divisible by anything. Suppose $F_m \mid F_{mk}$. If $m = 0$ the claim is $F_0 \mid F_0$. Otherwise write $m = m' + 1$; by the addition formula
$$F_{mk + m' + 1} = F_{mk}F_{m'} + F_{mk+1}F_{m'+1}.$$
The first term is a multiple of $F_{mk}$, hence of $F_m$; the second is a multiple of $F_{m'+1} = F_m$. So $F_m \mid F_{m(k+1)}$.
-/
