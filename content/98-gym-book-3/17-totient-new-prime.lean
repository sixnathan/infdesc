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
id: gym-book-3.totient-new-prime
title: "Totient of a new prime factor"
difficulty: 1
tags: totient number-theory
needs: modular
goal_form: intro hp h
---
-/

open Nat

/-- Suppose that $\varphi(mn) = \varphi(m)\,\varphi(n)$ whenever $m \perp n$. Let $p > 0$ be prime. If $p \nmid n$, then $\varphi(pn) = (p - 1)\,\varphi(n)$. (Book, Exercise 7.3.29) -/
theorem book3_totient_new_prime (mul : ∀ m n : ℕ, Nat.Coprime m n → φ (m * n) = φ m * φ n) (p n : ℕ) :
    p.Prime → ¬ p ∣ n → φ (p * n) = (p - 1) * φ n := by
  hint (hidden := true) "Try `intro hp h`."
  intro hp h
  hint (hidden := true) "A fact not met in the story: `Nat.totient_prime : p.Prime → φ p = p - 1`."
  hint (hidden := true) "$p \\nmid n$ makes $p$ and $n$ coprime, and $\\varphi(p) = p - 1$."
  hint (hidden := true) "Try `have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).mpr h`."
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).mpr h
  hint (hidden := true) "Try `rw [mul p n hc, Nat.totient_prime hp]`."
  rw [mul p n hc, Nat.totient_prime hp]

/-!
# On paper
As $p$ is prime and $p \nmid n$, $\gcd(p, n) = 1$, so $\varphi(pn) = \varphi(p)\varphi(n)$. And $\varphi(p) = p - 1$,
since $1, \dots, p - 1$ are all coprime to $p$ and $0$ is not.
-/
