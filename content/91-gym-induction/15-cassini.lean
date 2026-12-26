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
id: gym-induction.cassini
title: Cassini's identity
difficulty: 3
tags: fibonacci recurrences
needs: finite-sets
---

# Intro

The Fibonacci numbers: $F_0 = 0$, $F_1 = 1$, $F_{n+2} = F_n + F_{n+1}$. In Lean they are `fib`, with `fib_zero`, `fib_one` and `fib_add_two`.
-/

/-- The Fibonacci numbers: `fib 0 = 0`, `fib 1 = 1`, `fib (n + 2) = fib n + fib (n + 1)`. -/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

lemma fib_zero : fib 0 = 0 := rfl

lemma fib_one : fib 1 = 1 := rfl

lemma fib_add_two (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := rfl

/-- For every $n$, $F_{n+1}^2 - F_nF_{n+2} = (-1)^n$ (in $\mathbb{Z}$). -/
theorem gym_induction_cassini (n : ℕ) : (fib (n + 1) : ℤ) ^ 2 - fib n * fib (n + 2) = (-1) ^ n := by
  hint (hidden := true) "Induct on $n$. Write everything in terms of $a = F_k$ and $b = F_{k+1}$: the new left side is minus the old one."
  hint (hidden := true) "In the step, unfold $F_{k+3}$ and $F_{k+2}$ with `fib_add_two` (also in the hypothesis), `push_cast`, and finish with `linarith`."
  hint (hidden := true) "Try `induction n with | zero => rfl | succ k ih => ...`."
  induction n with
  | zero => rfl
  | succ k ih =>
    show (fib (k + 2) : ℤ) ^ 2 - fib (k + 1) * fib (k + 1 + 2) = (-1) ^ (k + 1)
    rw [fib_add_two (k + 1), fib_add_two k]
    rw [fib_add_two k] at ih
    push_cast at ih ⊢
    rw [pow_succ (-1 : ℤ) k]
    linarith

/-!
# On paper
By induction on $n$. For $n = 0$: $1 - 0 = 1$. For the step write $a = F_k$, $b = F_{k+1}$, so $F_{k+2} = a + b$ and $F_{k+3} = a + 2b$. The hypothesis says $b^2 - a(a+b) = (-1)^k$. Then
$$F_{k+2}^2 - F_{k+1}F_{k+3} = (a+b)^2 - b(a + 2b) = a^2 + ab - b^2 = -\big(b^2 - a(a+b)\big) = (-1)^{k+1}.$$
This is why an $8 \times 8$ square cut along Fibonacci lines seems to rearrange into a $5 \times 13$ rectangle.
-/
