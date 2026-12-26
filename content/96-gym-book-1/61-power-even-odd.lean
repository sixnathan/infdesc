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
id: gym-book-1.power-even-odd
title: "Even and odd powers"
difficulty: 3
tags: functions parity induction
needs: strong-induction
blocked_theorems: Even.neg_pow Odd.neg_pow neg_one_pow_eq_one_iff_even Even.neg_one_pow Odd.neg_one_pow
---
-/

/-- Let $n \in \mathbb{N}$. $f(x) = x^n$ is even ($f(-x) = f(x)$ for all $x \in \mathbb{R}$) if and only if $n$ is even, and odd ($f(-x) = -f(x)$) if and only if $n$ is odd. (Book, Exercise 3.E.5) -/
theorem book1_power_even_odd (n : ℕ) : ((∀ x : ℝ, (-x) ^ n = x ^ n) ↔ Even n) ∧
    ((∀ x : ℝ, (-x) ^ n = -x ^ n) ↔ Odd n) := by
  hint (hidden := true) "First prove $(-x)^{2k} = x^{2k}$ for all $x$ and $k$, by induction on $k$. Then $(-x)^{2k+1} = -x^{2k+1}$, and the forward directions only need $x = 1$; split $n$ with `Nat.even_or_odd n`."
  hint (hidden := true) "In the induction step, write $2(k+1)$ as $2k + 1 + 1$ and use `pow_succ` twice on each side. `Even n` unfolds to `∃ r, n = r + r`, `Odd n` to `∃ k, n = 2 * k + 1`."
  hint (hidden := true) "Try `have key : ∀ (x : ℝ) (k : ℕ), (-x) ^ (2 * k) = x ^ (2 * k) := by ...`."
  have key : ∀ (x : ℝ) (k : ℕ), (-x) ^ (2 * k) = x ^ (2 * k) := by
    intro x k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ, pow_succ, pow_succ x, pow_succ x, ih]
      ring
  constructor
  · constructor
    · intro h
      rcases Nat.even_or_odd n with he | ho
      · exact he
      · obtain ⟨k, rfl⟩ := ho
        have h1 := h 1
        rw [pow_succ, key] at h1
        norm_num at h1
    · rintro ⟨r, rfl⟩ x
      rw [show r + r = 2 * r by ring]
      exact key x r
  · constructor
    · intro h
      rcases Nat.even_or_odd n with he | ho
      · obtain ⟨r, rfl⟩ := he
        have h1 := h 1
        rw [show r + r = 2 * r by ring, key] at h1
        norm_num at h1
      · exact ho
    · rintro ⟨k, rfl⟩ x
      rw [pow_succ, pow_succ, key]
      ring

/-!
# On paper
First, $(-x)^{2k} = x^{2k}$ for all $x$, by induction on $k$: it holds for $k = 0$, and
$(-x)^{2k+2} = (-x)^{2k}(-x)(-x) = x^{2k} \cdot x \cdot x = x^{2k+2}$. So if $n = 2k$ is even,
$(-x)^n = x^n$, and if $n = 2k + 1$ is odd, $(-x)^n = (-x)^{2k}(-x) = -x^n$.

Conversely, if $x^n$ is even then $(-1)^n = 1^n = 1$, which forces $n$ to be even (for odd $n$, $(-1)^n = -1 \ne 1$). If $x^n$ is odd then $(-1)^n = -1$; were $n$ even we would get $1 = -1$. So $n$ is odd.
-/
