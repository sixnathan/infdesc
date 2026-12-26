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
id: gym-book-3.prime-irreducible
title: "Primes are irreducible"
difficulty: 2
tags: primes number-theory
needs: primes equivalence-relations
goal_form: intro h
---

# Intro
A nonzero nonunit $p \in \mathbb{Z}$ is *prime* if $p \mid ab \Rightarrow p \mid a \lor p \mid b$; *irreducible* if $p = mn \Rightarrow$ $m$ or $n$ is a unit.
-/

/-- Ring-theoretic primality in `ℤ` (Definition 7.2.1); a unit is a divisor of `1`. -/
def IsPrimeZ (p : ℤ) : Prop := p ≠ 0 ∧ ¬ p ∣ 1 ∧ ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Irreducibility in `ℤ` (Definition 7.2.6). -/
def IsIrreducibleZ (a : ℤ) : Prop := a ≠ 0 ∧ ¬ a ∣ 1 ∧ ∀ m n, a = m * n → m ∣ 1 ∨ n ∣ 1

/-- If $p \in \mathbb{Z}$ is (ring-theoretically) prime, then $p$ is irreducible. (Book, Exercise 7.2.9) -/
theorem book3_prime_irreducible (p : ℤ) :
    IsPrimeZ p → IsIrreducibleZ p := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "If $p = mn$ then $p \\mid mn$, so $p \\mid m$ or $p \\mid n$. Say $m = pk$; then $p = pkn$, and cancelling $p \\ne 0$ gives $kn = 1$."
  hint (hidden := true) "`mul_left_cancel₀ h0 e` cancels `p` from `e : p * x = p * y` when `h0 : p ≠ 0`."
  hint (hidden := true) "Try `obtain ⟨h0, hu, hp⟩ := h`."
  obtain ⟨h0, hu, hp⟩ := h
  refine ⟨h0, hu, fun m n hmn => ?_⟩
  rcases hp m n ⟨1, by rw [hmn]; ring⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
  · right
    have e : p * (k * n) = p * 1 := by
      calc p * (k * n) = (p * k) * n := by ring
        _ = p * 1 := by rw [← hk, ← hmn]; ring
    exact ⟨k, by rw [mul_comm, mul_left_cancel₀ h0 e]⟩
  · left
    have e : p * (m * k) = p * 1 := by
      calc p * (m * k) = m * (p * k) := by ring
        _ = p * 1 := by rw [← hk, ← hmn]; ring
    exact ⟨k, (mul_left_cancel₀ h0 e).symm⟩

/-!
# On paper
$p$ is a nonzero nonunit by assumption. Suppose $p = mn$. Then $p \mid mn$, so $p \mid m$ or $p \mid n$.
If $p \mid m$, write $m = pk$; then $p = pkn$, and since $p \neq 0$ we get $kn = 1$, so $n$ is a unit. If $p \mid n$,
write $n = pk$; then $p = pmk$ and $mk = 1$, so $m$ is a unit. Either way one factor is a unit, so $p$ is irreducible.
-/
