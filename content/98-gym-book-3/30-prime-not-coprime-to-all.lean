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
id: gym-book-3.prime-not-coprime-to-all
title: "A prime is not coprime to everything else"
difficulty: 1
tags: number-theory primes gcd
---

# Intro
`Prime p` is Mathlib's ring-theoretic primality, the book's Definition 7.2.1.
-/

/-- Always, sometimes or never: a prime $p \in \mathbb{Z}$ is coprime to all integers $a \neq p$. Never. (Book, Exercise 7.E.27) -/
theorem book3_prime_not_coprime_to_all (p : ℤ) (hp : Prime p) :
    ¬ ∀ a : ℤ, a ≠ p → Int.gcd p a = 1 := by
  hint (hidden := true) "Try $a = 0$: $\\gcd(p, 0) = |p| \\neq 1$ since a prime is not a unit, and $0 \\neq p$ since primes are nonzero."
  hint (hidden := true) "`Prime.ne_zero hp`, `Int.gcd_zero_right`, `Prime.not_isUnit hp` and `Int.isUnit_iff_natAbs_eq`."
  hint (hidden := true) "Try `intro h`."
  intro h
  have := h 0 (Prime.ne_zero hp).symm
  rw [Int.gcd_zero_right] at this
  exact Prime.not_isUnit hp (Int.isUnit_iff_natAbs_eq.mpr this)

/-!
# On paper
Primes are nonzero, so $0 \neq p$. But $\gcd(p, 0) = |p|$, and $|p| \neq 1$ because a prime is not a unit. So $p$ is not
coprime to $0$; since this works for every prime $p$, the conclusion never holds.
-/
