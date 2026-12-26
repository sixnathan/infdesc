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
id: gym-book-3.prime-gaps
title: "Arbitrarily long runs of composites"
difficulty: 2
tags: primes number-theory factorial
needs: primes
---

# Intro
"Composite" is read as "at least $2$ and not prime"; the starting point $a$ is taken in $\mathbb{N}$, which is stronger than the book's $a \in \mathbb{Z}$.
-/

open Nat

/-- For every $n \in \mathbb{N}$ there is an integer $a$ such that $a, a + 1, \dots, a + n$ are all composite. (Book, Exercise 7.3.50) -/
theorem book3_prime_gaps (n : ℕ) : ∃ a : ℕ, ∀ i ≤ n, 2 ≤ a + i ∧ ¬ (a + i).Prime := by
  hint (hidden := true) "Take $a = (n+2)! + 2$. Then $a + i = (n+2)! + (i + 2)$ is divisible by $i + 2$, and $2 \\leq i + 2 < a + i$."
  hint (hidden := true) "`Nat.dvd_factorial` gives `i + 2 ∣ (n + 2)!`; then `hp.eq_one_or_self_of_dvd` for a prime `hp` yields a contradiction, using `Nat.self_le_factorial`."
  hint (hidden := true) "Try `refine ⟨(n + 2)! + 2, fun i hi => ⟨by omega, fun hp => ?_⟩⟩`."
  refine ⟨(n + 2)! + 2, fun i hi => ⟨by omega, fun hp => ?_⟩⟩
  have hd : i + 2 ∣ (n + 2)! + 2 + i := by
    have h1 : i + 2 ∣ (n + 2)! := Nat.dvd_factorial (by omega) (by omega)
    rw [show (n + 2)! + 2 + i = (n + 2)! + (i + 2) by ring]
    exact dvd_add h1 (dvd_refl _)
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h
  · omega
  · have := Nat.self_le_factorial (n + 2)
    omega

/-!
# On paper
Let $a = (n+2)! + 2$. For $0 \leq i \leq n$, the number $i + 2$ lies between $2$ and $n + 2$, so it divides $(n+2)!$, and
hence divides $(n+2)! + (i + 2) = a + i$. Since $2 \leq i + 2 < a + i$, the number $a + i$ has a divisor other than
$1$ and itself, so it is composite.
-/
