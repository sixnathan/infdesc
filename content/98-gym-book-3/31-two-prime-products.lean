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
id: gym-book-3.two-prime-products
title: "pq = rs for primes"
difficulty: 2
tags: primes number-theory
needs: primes
---

# Intro
The book asks: always, sometimes or never $p = r$ and $q = s$? Sometimes. We also prove the swap is the only other possibility.
-/

/-- For positive primes $p, q, r, s$ with $pq = rs$: always $(p = r \wedge q = s)$ or $(p = s \wedge q = r)$; but not always $p = r$ and $q = s$. (Book, Exercise 7.E.28) -/
theorem book3_two_prime_products :
    (∀ p q r s : ℕ, p.Prime → q.Prime → r.Prime → s.Prime → p * q = r * s →
      (p = r ∧ q = s) ∨ (p = s ∧ q = r)) ∧
    ¬ (∀ p q r s : ℕ, p.Prime → q.Prime → r.Prime → s.Prime → p * q = r * s → p = r ∧ q = s) := by
  hint (hidden := true) "$p \\mid rs$, so $p \\mid r$ or $p \\mid s$; a prime dividing a prime equals it. Then cancel $p$. For the second part, $2 \\cdot 3 = 3 \\cdot 2$."
  hint (hidden := true) "`Nat.Prime.dvd_mul`, `Nat.prime_dvd_prime_iff_eq` and `Nat.eq_of_mul_eq_mul_left`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro p q r s hp hq hr hs h
    have hpd : p ∣ r * s := ⟨q, h.symm⟩
    rcases (Nat.Prime.dvd_mul hp).mp hpd with hd | hd
    · have e := (Nat.prime_dvd_prime_iff_eq hp hr).mp hd
      rw [e] at h
      left
      exact ⟨e, Nat.eq_of_mul_eq_mul_left hr.pos h⟩
    · have e := (Nat.prime_dvd_prime_iff_eq hp hs).mp hd
      rw [e, mul_comm r] at h
      right
      exact ⟨e, Nat.eq_of_mul_eq_mul_left hs.pos h⟩
  · intro h
    have := h 2 3 3 2 Nat.prime_two Nat.prime_three Nat.prime_three Nat.prime_two (by norm_num)
    omega

/-!
# On paper
Since $p \mid pq = rs$, Euclid's lemma gives $p \mid r$ or $p \mid s$. A prime's only positive divisors are $1$ and itself,
so $p = r$ or $p = s$. If $p = r$, cancelling $p$ from $pq = ps$ gives $q = s$; if $p = s$, cancelling from $pq = rp$
gives $q = r$. Both cases occur: $2 \cdot 3 = 3 \cdot 2$ has $p = 2 \neq 3 = r$. So "$p = r$ and $q = s$" holds only sometimes.
-/
