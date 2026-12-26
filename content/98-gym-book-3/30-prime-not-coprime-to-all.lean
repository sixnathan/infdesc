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
tags: primes gcd number-theory
needs: primes
goal_form: intro hp
---
-/

/-- A prime $p$ is not coprime to every natural number $a \neq p$. (Book, Exercise 7.E.27, for natural numbers) -/
theorem book3_prime_not_coprime_to_all (p : ℕ) :
    p.Prime → (¬ ∀ a : ℕ, a ≠ p → Nat.Coprime p a) := by
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint (hidden := true) "Which number $a \\neq p$ has $\\gcd(p, a) = p$?"
  hint (hidden := true) "Try $a = 0$: $\\gcd(p, 0) = p \\neq 1$, and $0 \\neq p$ since $p \\geq 2$."
  hint (hidden := true) "Try `intro h`, then `have h0 := h 0 (by have := hp.two_le; omega)`."
  intro h
  have h0 := h 0 (by have := hp.two_le; omega)
  hint (hidden := true) "Try `unfold Nat.Coprime at h0`, then `simp at h0`."
  unfold Nat.Coprime at h0
  simp at h0
  hint (hidden := true) "Try `have := hp.two_le`, then `omega`."
  have := hp.two_le
  omega

/-!
# On paper
Take $a = 0$. Since $p \geq 2$, $0 \neq p$. But $\gcd(p, 0) = p \neq 1$, so $p$ is not coprime to $0$.
-/
