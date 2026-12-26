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
id: gym-induction.fibonacci-addition
title: The Fibonacci addition formula
difficulty: 3
tags: fibonacci induction
needs: strong-induction division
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

/-- For all $m, n$, $F_{m+n+1} = F_mF_n + F_{m+1}F_{n+1}$. -/
theorem gym_induction_fibonacci_addition (m n : ℕ) :
    fib (m + n + 1) = fib m * fib n + fib (m + 1) * fib (n + 1) := by
  hint (hidden := true) "Induct on $n$ for all $m$ at once: the step uses the hypothesis at $m + 1$, since $m + (n+1) = (m+1) + n$."
  hint (hidden := true) "Generalise $m$ before the induction."
  hint (hidden := true) "Try `induction n generalizing m with | zero => ... | succ n ih => ...`."
  induction n generalizing m with
  | zero =>
    show fib (m + 1) = fib m * 0 + fib (m + 1) * 1
    ring
  | succ n ih =>
    have h := ih (m + 1)
    rw [show m + (n + 1) + 1 = m + 1 + n + 1 by ring, h, fib_add_two m, fib_add_two n]
    ring

/-!
# On paper
By induction on $n$, for all $m$ simultaneously. For $n = 0$: $F_{m+1} = F_m \cdot 0 + F_{m+1} \cdot 1$. Suppose the formula holds for $n$ and every $m$. Applying it to $m + 1$:
$$F_{m+n+2} = F_{m+1}F_n + F_{m+2}F_{n+1} = F_{m+1}F_n + (F_m + F_{m+1})F_{n+1} = F_mF_{n+1} + F_{m+1}F_{n+2}.$$
That is the formula for $n + 1$ and $m$. Fixing $m$ first would fail: the step needs a different $m$.
-/
