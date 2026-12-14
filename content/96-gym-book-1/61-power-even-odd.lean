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
difficulty: 2
tags: functions parity
---
-/

/-- Let $n \in \mathbb{N}$. $f(x) = x^n$ is even ($f(-x) = f(x)$ for all $x \in \mathbb{R}$) if and only if $n$ is even, and odd ($f(-x) = -f(x)$) if and only if $n$ is odd. (Book, Exercise 3.E.5) -/
theorem book1_power_even_odd (n : ℕ) : ((∀ x : ℝ, (-x) ^ n = x ^ n) ↔ Even n) ∧
    ((∀ x : ℝ, (-x) ^ n = -x ^ n) ↔ Odd n) := by
  hint (hidden := true) "The forward directions only need $x = 1$: $(-1)^n = 1$ forces $n$ even, $(-1)^n = -1$ forces $n$ odd. The backward ones are `Even.neg_pow` and `Odd.neg_pow`."
  hint (hidden := true) "`neg_one_pow_eq_one_iff_even (by norm_num)` decides $(-1)^n = 1$. For the odd case, split with `Nat.even_or_odd n`."
  hint (hidden := true) "Try `constructor`, then `constructor` again."
  constructor
  · constructor
    · intro h
      have h1 := h 1
      rw [one_pow] at h1
      exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h1
    · intro hn x
      exact hn.neg_pow x
  · constructor
    · intro h
      have h1 := h 1
      rw [one_pow] at h1
      rcases Nat.even_or_odd n with he | ho
      · rw [he.neg_pow, one_pow] at h1
        norm_num at h1
      · exact ho
    · intro hn x
      exact hn.neg_pow x

/-!
# On paper
If $n$ is even, $n = 2k$, then $(-x)^n = ((-x)^2)^k = (x^2)^k = x^n$. If $n$ is odd, $(-x)^n = (-x)^{n-1}(-x) = -x^n$.

Conversely, if $x^n$ is even then $(-1)^n = 1^n = 1$, which forces $n$ to be even (for odd $n$, $(-1)^n = -1 \ne 1$). If $x^n$ is odd then $(-1)^n = -1$; were $n$ even we would get $1 = -1$. So $n$ is odd.
-/
