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
tags: number-theory totient
---

# Intro
Stated for natural $n$ (Mathlib's totient is defined on $\mathbb{N}$).
-/

open Nat

/-- Let $p > 0$ be prime. If $p \nmid n$, then $\varphi(pn) = (p - 1)\,\varphi(n)$. (Book, Exercise 7.3.29) -/
theorem book3_totient_new_prime (p n : ℕ) (hp : p.Prime) (h : ¬ p ∣ n) : φ (p * n) = (p - 1) * φ n := by
  hint (hidden := true) "$p \\nmid n$ makes $p$ and $n$ coprime, the totient is multiplicative on coprime factors, and $\\varphi(p) = p - 1$."
  hint (hidden := true) "`Nat.Prime.coprime_iff_not_dvd`, `Nat.totient_mul` and `Nat.totient_prime`."
  hint (hidden := true) "Try `rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).mpr h), Nat.totient_prime hp]`."
  rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).mpr h), Nat.totient_prime hp]

/-!
# On paper
As $p$ is prime and $p \nmid n$, $\gcd(p, n) = 1$. By the Chinese remainder theorem, $x \mapsto (x \bmod p, x \bmod n)$
is a bijection from residues modulo $pn$ to pairs of residues, and $x \perp pn$ iff $x \perp p$ and $x \perp n$.
So $\varphi(pn) = \varphi(p)\varphi(n)$, and $\varphi(p) = p - 1$ since $1, \dots, p - 1$ are all coprime to $p$.
-/
