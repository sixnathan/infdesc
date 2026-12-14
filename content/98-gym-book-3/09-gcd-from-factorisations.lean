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
id: gym-book-3.gcd-from-factorisations
title: "gcd from prime factorisations"
difficulty: 3
tags: number-theory gcd primes
---

# Intro
The distinct primes $p_1, \dots, p_r$ are the elements of a finite set $s$; the exponents are functions $k, \ell$ of the prime.
-/

open Finset

/-- Let $p_1, \dots, p_r$ be distinct primes and $k_i, \ell_i \in \mathbb{N}$. Then $\gcd\left(\prod_i p_i^{k_i}, \prod_i p_i^{\ell_i}\right) = \prod_i p_i^{\min\{k_i, \ell_i\}}$. (Book, Exercise 7.2.18) -/
theorem book3_gcd_from_factorisations (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k l : ℕ → ℕ) :
    Nat.gcd (∏ p ∈ s, p ^ k p) (∏ p ∈ s, p ^ l p) = ∏ p ∈ s, p ^ min (k p) (l p) := by
  hint (hidden := true) "Induct on $s$. Adding a prime $a \\notin s$ multiplies each side by a power of $a$; $a$ is coprime to the products over $s$, and $\\gcd(a^x A, a^y B) = \\gcd(a^x, a^y)\\gcd(A, B)$ when $a \\perp A, B$."
  hint (hidden := true) "Useful: `Nat.Coprime.gcd_mul`, `Nat.Coprime.gcd_mul_right_cancel`, `Nat.Coprime.gcd_mul_left_cancel`, `Nat.Coprime.pow_left`, `Prime.dvd_finsetProd_iff`, and `Nat.gcd_eq_left (Nat.pow_dvd_pow a h)`."
  hint (hidden := true) "Try `induction s using Finset.induction_on with`."
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hap : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ← ih hs']
    have cop : ∀ f : ℕ → ℕ, Nat.Coprime a (∏ p ∈ s, p ^ f p) := by
      intro f
      rw [Nat.Prime.coprime_iff_not_dvd hap]
      intro hd
      obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hap) _).mp hd
      have := (Nat.prime_dvd_prime_iff_eq hap (hs' q hq)).mp (hap.dvd_of_dvd_pow hdq)
      rw [this] at ha
      exact ha hq
    have h1 : Nat.Coprime (a ^ l a) (∏ p ∈ s, p ^ l p) := Nat.Coprime.pow_left _ (cop l)
    have h2 : Nat.Coprime (∏ p ∈ s, p ^ k p) (a ^ l a) := (Nat.Coprime.pow_left _ (cop k)).symm
    have h3 : Nat.Coprime (a ^ k a) (∏ p ∈ s, p ^ l p) := Nat.Coprime.pow_left _ (cop l)
    rw [Nat.Coprime.gcd_mul _ h1, Nat.Coprime.gcd_mul_right_cancel _ h2,
      Nat.Coprime.gcd_mul_left_cancel _ h3]
    have e : Nat.gcd (a ^ k a) (a ^ l a) = a ^ min (k a) (l a) := by
      rcases le_total (k a) (l a) with h | h
      · rw [min_eq_left h]
        exact Nat.gcd_eq_left (Nat.pow_dvd_pow a h)
      · rw [min_eq_right h]
        exact Nat.gcd_eq_right (Nat.pow_dvd_pow a h)
    rw [e]

/-!
# On paper
Induct on the number of primes. With none, both sides are $1$. Add a prime $a$ not among $p_1, \dots, p_r$,
and let $A = \prod p_i^{k_i}$, $B = \prod p_i^{\ell_i}$. No $p_i$ equals $a$, so $a \nmid A, B$ and $a^x \perp A, B$.
Then $\gcd(a^x A, a^y B) = \gcd(a^x A, a^y)\gcd(a^x A, B)$ as $a^y \perp B$; the first factor is $\gcd(a^x, a^y)$
since $A \perp a^y$, the second $\gcd(A, B)$ since $a^x \perp B$. Finally $\gcd(a^x, a^y) = a^{\min(x, y)}$, because
the smaller power divides the larger, and $\gcd(A, B)$ is given by induction.
-/
