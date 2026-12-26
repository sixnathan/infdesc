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
id: gym-book-3.primes-outside-twelve-powers
title: "Primes dividing no 12^k − 1"
difficulty: 3
tags: fermat primes number-theory
needs: modular
goal_form: intro hp
---

# Intro
Only positive primes are considered: the book's set $A$ lies in $\mathbb{N}$, so negative primes are trivially outside it. The story's `fermat_little` may be used.
-/

/-- Let $A = \{n \in \mathbb{N} \mid \exists k > 0,\ n \mid 12^k - 1\}$. The positive primes not in $A$ are exactly $2$ and $3$. (Book, Exercise 7.E.14) -/
theorem book3_primes_outside_twelve_powers (p : ℕ) :
    p.Prime → ((∀ k : ℕ, 0 < k → ¬ p ∣ 12 ^ k - 1) ↔ p = 2 ∨ p = 3) := by
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint (hidden := true) "$12^k - 1$ is odd and $\\equiv 2 \\pmod 3$, so $2, 3 \\notin A$. Any other prime $p$ does not divide $12 = 2^2 \\cdot 3$, and Fermat gives $p \\mid 12^p - 12 = 12(12^{p-1} - 1)$, so $p \\mid 12^{p-1} - 1$."
  hint (hidden := true) "For the direction \"2 or 3\": write `k = j + 1`, rewrite `pow_succ`, and `omega` handles `12 ^ j * 12 - 1`. For the other: `fermat_little p hp 12`, `Int.natCast_dvd_natCast` and `Nat.Prime.dvd_mul`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h
    by_contra h23
    push Not at h23
    have hcop : ¬ p ∣ 12 := by
      intro hd
      rw [show (12 : ℕ) = 2 * 2 * 3 by norm_num] at hd
      rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd <;>
        exact h23.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      · exact h23.2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
    apply h (p - 1) (by have := hp.two_le; omega)
    have hf := fermat_little p hp 12
    rw [Int.modEq_iff_dvd] at hf
    have hpos : 1 ≤ 12 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
    have e : (12 : ℤ) - 12 ^ p = 12 * -(((12 ^ (p - 1) - 1 : ℕ) : ℤ)) := by
      rw [Nat.cast_sub hpos]
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
      rw [hq, Nat.add_sub_cancel]
      push_cast
      ring
    push_cast at hf
    rw [e] at hf
    have : p ∣ 12 * (12 ^ (p - 1) - 1) := by
      rw [← Int.natCast_dvd_natCast]
      push_cast [hpos]
      rw [Nat.cast_sub hpos] at hf
      push_cast at hf
      have := dvd_neg.mpr hf
      rw [mul_neg, neg_neg] at this
      exact this
    rcases (Nat.Prime.dvd_mul hp).mp this with h12 | h12
    · exact absurd h12 hcop
    · exact h12
  · rintro (rfl | rfl) k hk
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have : 0 < 12 ^ j := by positivity
      rw [pow_succ]
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have : 0 < 12 ^ j := by positivity
      rw [pow_succ]
      omega

/-!
# On paper
For $k > 0$, $12^k - 1$ is odd, and $12^k - 1 \equiv -1 \equiv 2 \pmod 3$; so neither $2$ nor $3$ divides any
$12^k - 1$, i.e. $2, 3 \notin A$. Conversely let $p \neq 2, 3$ be prime. Then $p \nmid 12 = 2 \cdot 2 \cdot 3$ by Euclid's lemma.
Fermat's little theorem gives $p \mid 12^p - 12 = 12\,(12^{p-1} - 1)$, so $p \mid 12^{p-1} - 1$ with $p - 1 > 0$, and
$p \in A$. Hence the primes outside $A$ are exactly $2$ and $3$.
-/
