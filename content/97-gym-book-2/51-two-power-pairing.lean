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
id: gym-book-2.two-power-pairing
title: A pairing via powers of two
difficulty: 3
tags: countability bijections
needs: strong-induction injections
---
-/

/-- The function $p : \mathbb{N} \times \mathbb{N} \to \mathbb{N}$, $p(x, y) = 2^x(2y + 1) - 1$, is a bijection (so $\mathbb{N} \times \mathbb{N}$ is countable). (Book, Exercise 6.2.6) -/
theorem gym_book2_two_power_pairing :
    Function.Bijective (fun p : ℕ × ℕ => 2 ^ p.1 * (2 * p.2 + 1) - 1) := by
  hint (hidden := true) "Every $m \\ge 1$ is uniquely $2^x \\cdot (\\text{odd})$. Uniqueness: induct on $x$, comparing parities and halving. Existence: strong induction, halving while even."
  hint (hidden := true) "Prove `∀ x x' y y' : ℕ, 2 ^ x * (2 * y + 1) = 2 ^ x' * (2 * y' + 1) → x = x' ∧ y = y'` by induction on `x`, and `∀ m, 0 < m → ∃ x y, 2 ^ x * (2 * y + 1) = m` by strong induction."
  hint (hidden := true) "Try `have key : ∀ x x' y y' : ℕ, 2 ^ x * (2 * y + 1) = 2 ^ x' * (2 * y' + 1) → x = x' ∧ y = y'`."
  have key : ∀ x x' y y' : ℕ, 2 ^ x * (2 * y + 1) = 2 ^ x' * (2 * y' + 1) → x = x' ∧ y = y' := by
    intro x
    induction x with
    | zero =>
      intro x' y y' h
      cases x' with
      | zero =>
        simp at h
        exact ⟨rfl, h⟩
      | succ m =>
        rw [pow_zero, one_mul] at h
        have h2 : 2 ∣ 2 * y + 1 := ⟨2 ^ m * (2 * y' + 1), by rw [h, pow_succ]; ring⟩
        omega
    | succ m ih =>
      intro x' y y' h
      cases x' with
      | zero =>
        rw [pow_zero, one_mul] at h
        have h2 : 2 ∣ 2 * y' + 1 := ⟨2 ^ m * (2 * y + 1), by rw [← h, pow_succ]; ring⟩
        omega
      | succ m' =>
        have h' : 2 ^ m * (2 * y + 1) = 2 ^ m' * (2 * y' + 1) := by
          rw [pow_succ, pow_succ] at h
          have h3 : 2 * (2 ^ m * (2 * y + 1)) = 2 * (2 ^ m' * (2 * y' + 1)) := by linarith
          omega
        obtain ⟨h4, h5⟩ := ih m' y y' h'
        exact ⟨by rw [h4], h5⟩
  have surj : ∀ m, 0 < m → ∃ x y, 2 ^ x * (2 * y + 1) = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨x, y, hxy⟩ := ih k (by omega) (by omega)
        exact ⟨x + 1, y, by rw [pow_succ]; linarith⟩
      · exact ⟨0, k, by simp; omega⟩
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only at h
    have hp1 : 0 < 2 ^ x * (2 * y + 1) := by positivity
    have hp2 : 0 < 2 ^ x' * (2 * y' + 1) := by positivity
    obtain ⟨rfl, rfl⟩ := key x x' y y' (by omega)
    rfl
  · intro n
    obtain ⟨x, y, hxy⟩ := surj (n + 1) (by omega)
    exact ⟨(x, y), by simp only; omega⟩

/-!
# On paper
Since $2^x(2y + 1) \ge 1$, it suffices to show every $m \ge 1$ is $2^x(2y + 1)$ for exactly one pair $(x, y)$.

Existence, by strong induction on $m$: if $m$ is odd, $m = 2^0(2y + 1)$. If $m$ is even, $m = 2k$ with $1 \le k < m$, so $k = 2^x(2y+1)$ and $m = 2^{x+1}(2y+1)$.

Uniqueness, by induction on $x$: suppose $2^x(2y+1) = 2^{x'}(2y'+1)$. If exactly one of $x, x'$ is $0$, one side is odd and the other even, which is impossible. If both are $0$, then $y = y'$. If both are positive, halve both sides and apply the induction hypothesis to get $x - 1 = x' - 1$ and $y = y'$.
-/
