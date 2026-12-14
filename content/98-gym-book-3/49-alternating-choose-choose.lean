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
id: gym-book-3.alternating-choose-choose
title: "An alternating sum of products of binomials"
difficulty: 3
tags: combinatorics binomial alternating-sums
---

# Intro
The book omits a hypothesis: for $\ell = n$ the sum is $(-1)^n$. We assume $\ell < n$.
-/

open Finset

/-- For $\ell < n$: $\sum_{k=0}^{n} (-1)^k \binom{n}{k}\binom{k}{\ell} = 0$. (Book, Exercise 8.2.27) -/
theorem book3_alternating_choose_choose (n l : ℕ) (hl : l < n) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((n.choose k : ℤ) * (k.choose l : ℤ)) = 0 := by
  hint (hidden := true) "Terms with $k < \\ell$ vanish. For $k = \\ell + j$, $\\binom{n}{k}\\binom{k}{\\ell} = \\binom{n}{\\ell}\\binom{n-\\ell}{j}$, so the sum is $(-1)^\\ell\\binom{n}{\\ell}$ times the alternating sum of row $n - \\ell \\geq 1$, which is $0$."
  hint (hidden := true) "Split the range with `show n + 1 = l + (n - l + 1)` and `Finset.sum_range_add`; `Nat.choose_eq_zero_of_lt`, `Nat.choose_mul` and `Int.alternating_sum_range_choose` do the rest."
  hint (hidden := true) "Try `rw [show n + 1 = l + (n - l + 1) by omega, Finset.sum_range_add]`."
  rw [show n + 1 = l + (n - l + 1) by omega, Finset.sum_range_add]
  have h1 : ∑ k ∈ range l, (-1 : ℤ) ^ k * ((n.choose k : ℤ) * (k.choose l : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt hk]
    simp
  have h2 : ∀ j ∈ range (n - l + 1), (-1 : ℤ) ^ (l + j) * ((n.choose (l + j) : ℤ) * ((l + j).choose l : ℤ))
      = (-1) ^ l * (n.choose l : ℤ) * ((-1) ^ j * ((n - l).choose j : ℤ)) := by
    intro j _
    have h := Nat.choose_mul (n := n) (k := l + j) (s := l) (by omega)
    rw [show l + j - l = j by omega] at h
    rw [← Nat.cast_mul, h, pow_add]
    push_cast
    ring
  rw [h1, zero_add, Finset.sum_congr rfl h2, ← Finset.mul_sum, Int.alternating_sum_range_choose]
  have : n - l ≠ 0 := by omega
  simp [this]

/-!
# On paper
If $k < \ell$ then $\binom{k}{\ell} = 0$. For $k = \ell + j$, choosing a $k$-subset of $[n]$ and then an $\ell$-subset of it is the same as
choosing the $\ell$-subset first and then $j$ more elements from the other $n - \ell$: $\binom{n}{k}\binom{k}{\ell} = \binom{n}{\ell}\binom{n-\ell}{j}$.
So the sum is $(-1)^\ell \binom{n}{\ell} \sum_{j=0}^{n-\ell} (-1)^j \binom{n-\ell}{j} = (-1)^\ell\binom{n}{\ell}(1-1)^{n-\ell} = 0$, as $n - \ell \geq 1$.
-/
