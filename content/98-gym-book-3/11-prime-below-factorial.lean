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
id: gym-book-3.prime-below-factorial
title: "A prime between n and n!"
difficulty: 2
tags: primes number-theory factorial
needs: primes
goal_form: intro hn
---

# Intro
Stated for natural $n$ and $k$ (for $n > 2$ only positive $k$ can lie in the range anyway).
-/

open Nat

/-- Let $n > 2$. Then some prime $k$ satisfies $n < k < n!$. (Book, Exercise 7.2.23) -/
theorem book3_prime_below_factorial (n : ℕ) :
    2 < n → ∃ k, n < k ∧ k < n ! ∧ k.Prime := by
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint (hidden := true) "Take a prime divisor $q$ of $n! - 1 \\geq 5$. If $q \\leq n$ then $q \\mid n!$, so $q \\mid 1$. And $q \\leq n! - 1$."
  hint (hidden := true) "`Nat.factorial_le` gives `3 ! ≤ n !`; `Nat.exists_prime_and_dvd`, `Nat.dvd_factorial`, `Nat.dvd_sub` and `Nat.le_of_dvd` do the rest."
  hint (hidden := true) "Try `have h6 : 3 ! ≤ n ! := Nat.factorial_le (by omega)`."
  have h6 : 3 ! ≤ n ! := Nat.factorial_le (by omega)
  have h3 : (3 : ℕ)! = 6 := by decide
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (n := n.factorial - 1) (by omega)
  refine ⟨q, ?_, ?_, hq⟩
  · by_contra hle
    have h1 : q ∣ n ! := Nat.dvd_factorial hq.pos (by omega)
    have h2 : q ∣ n.factorial - (n.factorial - 1) := Nat.dvd_sub h1 hqd
    have h4 : n.factorial - (n.factorial - 1) = 1 := by omega
    rw [h4] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  · have := Nat.le_of_dvd (by omega) hqd
    omega

/-!
# On paper
Since $n \geq 3$, $n! \geq 6$, so $N = n! - 1 \geq 5$ has a prime divisor $q$, and $q \leq N < n!$. If $q \leq n$,
then $q$ is one of the factors of $n!$, so $q \mid n!$; together with $q \mid n! - 1$ this gives $q \mid 1$, which is
absurd. Hence $n < q < n!$.
-/
