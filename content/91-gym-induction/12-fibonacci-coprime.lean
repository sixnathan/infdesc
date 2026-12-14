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
id: gym-induction.fibonacci-coprime
title: Neighbours share no factor
difficulty: 2
tags: fibonacci divisibility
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

/-- For every $n$, $\gcd(F_n, F_{n+1}) = 1$. -/
theorem gym_induction_fibonacci_coprime (n : ℕ) : Nat.Coprime (fib n) (fib (n + 1)) := by
  hint (hidden := true) "Induct on $n$. A common divisor of $F_{k+1}$ and $F_k + F_{k+1}$ also divides $F_k$."
  hint (hidden := true) "In the step, `Nat.coprime_add_self_right` removes the added $F_{k+1}$."
  hint (hidden := true) "Try `induction n with | zero => rfl | succ k ih => ...`."
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [fib_add_two, Nat.coprime_add_self_right]
    exact ih.symm

/-!
# On paper
By induction on $n$. For $n = 0$, $\gcd(0, 1) = 1$. Suppose $\gcd(F_k, F_{k+1}) = 1$, and let $d$ divide both $F_{k+1}$ and $F_{k+2} = F_k + F_{k+1}$. Then $d$ divides the difference $F_k$, so $d$ is a common divisor of $F_k$ and $F_{k+1}$, hence $d = 1$. So $\gcd(F_{k+1}, F_{k+2}) = 1$. This is Euclid's algorithm run backwards: on $F_{n+1}, F_n$ it takes $n$ steps, the most for numbers of that size.
-/
