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
id: gym-book-1.two-three-encoding
title: "Encoding pairs as 2^m 3^n"
difficulty: 3
tags: injective primes
needs: primes
---
-/

/-- The function $e : \mathbb{N} \times \mathbb{N} \to \mathbb{N}$, $e(m, n) = 2^m \cdot 3^n$, is injective. (Book, Exercise 3.2.22) -/
theorem book1_two_three_encoding : Function.Injective (fun p : ℕ × ℕ ↦ 2 ^ p.1 * 3 ^ p.2) := by
  hint (hidden := true) "First show $m = m'$: if $m < m'$, cancel $2^m$ to get $3^n = 2^{m' - m} \\cdot 3^{n'}$, odd $=$ even. Then cancel $2^m$ and compare powers of $3$."
  hint (hidden := true) "Prove a lemma `∀ a b c d, a < c → 2 ^ a * 3 ^ b ≠ 2 ^ c * 3 ^ d` with `Nat.eq_of_mul_eq_mul_left`, `Odd.pow` and `even_two_mul`; finish with `Nat.pow_right_injective`."
  hint (hidden := true) "Try `have key : ∀ a b c d : ℕ, a < c → 2 ^ a * 3 ^ b ≠ 2 ^ c * 3 ^ d := by`."
  have key : ∀ a b c d : ℕ, a < c → 2 ^ a * 3 ^ b ≠ 2 ^ c * 3 ^ d := by
    intro a b c d hac h
    obtain ⟨k, rfl⟩ : ∃ k, c = a + k + 1 := ⟨c - a - 1, by omega⟩
    have h2 : 3 ^ b = 2 * (2 ^ k * 3 ^ d) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ a by positivity)
      rw [h]
      ring
    have hodd : Odd (3 ^ b) := Odd.pow (by decide)
    rw [h2] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_two_mul _)
  rintro ⟨m, n⟩ ⟨m', n'⟩ h
  have h' : 2 ^ m * 3 ^ n = 2 ^ m' * 3 ^ n' := h
  have hm : m = m' := by
    rcases lt_trichotomy m m' with hlt | heq | hgt
    · exact absurd h' (key m n m' n' hlt)
    · exact heq
    · exact absurd h'.symm (key m' n' m n hgt)
  rw [hm] at h'
  have hn : 3 ^ n = 3 ^ n' := Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ m' by positivity) h'
  rw [hm, Nat.pow_right_injective (le_of_lt (by norm_num : 2 < 3)) hn]

/-!
# On paper
Suppose $2^m 3^n = 2^{m'} 3^{n'}$. If $m < m'$, divide by $2^m$: $3^n = 2^{m' - m} 3^{n'}$. The left side is odd and the right side is even, as $m' - m \ge 1$: a contradiction. Symmetrically $m > m'$ is impossible, so $m = m'$. Dividing by $2^m$ gives $3^n = 3^{n'}$, and since $k \mapsto 3^k$ is strictly increasing, $n = n'$. Hence $(m, n) = (m', n')$.
-/
