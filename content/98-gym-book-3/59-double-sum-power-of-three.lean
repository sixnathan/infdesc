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
id: gym-book-3.double-sum-power-of-three
title: "A double sum equal to n·3ⁿ⁻¹"
difficulty: 3
tags: combinatorics binomial double-counting
---
-/

open Finset

/-- For all $n \in \mathbb{N}$: $\sum_{k=1}^{n} \sum_{\ell=0}^{n-k} k\binom{n}{k}\binom{n-k}{\ell} = n \cdot 3^{n-1}$. (Book, Exercise 8.E.14) -/
theorem book3_double_sum_power_of_three (n : ℕ) :
    ∑ k ∈ Icc 1 n, ∑ l ∈ range (n - k + 1), k * n.choose k * (n - k).choose l = n * 3 ^ (n - 1) := by
  hint (hidden := true) "Both sides count pairs ($x \\in [n]$, a colouring of the other $n - 1$ elements in three colours), seen as: a set $A$ of size $k$ with a marked $x$, and a set $B$ disjoint from $A$. Algebraically: the inner sum is $k\\binom{n}{k}2^{n-k}$; then $k\\binom{n}{k} = n\\binom{n-1}{k-1}$ and the binomial theorem gives $(1 + 2)^{n-1}$."
  hint (hidden := true) "`Finset.mul_sum` and `Nat.sum_range_choose` for the inner sum; for $n = m + 1$ reindex `Icc 1 (m + 1)` by `Finset.Ico_add_one_right_eq_Icc` and `Finset.sum_Ico_eq_sum_range`, use `Nat.add_one_mul_choose_eq`, and `add_pow 1 2 m`."
  hint (hidden := true) "Try `have inner : ∀ k ∈ Icc 1 n, ∑ l ∈ range (n - k + 1), k * n.choose k * (n - k).choose l = k * n.choose k * 2 ^ (n - k) := by`."
  have inner : ∀ k ∈ Icc 1 n, ∑ l ∈ range (n - k + 1), k * n.choose k * (n - k).choose l
      = k * n.choose k * 2 ^ (n - k) := by
    intro k _
    rw [← Finset.mul_sum, Nat.sum_range_choose]
  rw [Finset.sum_congr rfl inner]
  cases n with
  | zero => simp
  | succ m =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show m + 1 + 1 - 1 = m + 1 by omega]
    have e : ∀ j ∈ range (m + 1), (1 + j) * (m + 1).choose (1 + j) * 2 ^ (m + 1 - (1 + j))
        = (m + 1) * (m.choose j * 2 ^ (m - j)) := by
      intro j _
      have h := Nat.add_one_mul_choose_eq m j
      rw [show m + 1 - (1 + j) = m - j by omega, add_comm 1 j, mul_comm (j + 1), ← h]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, show m + 1 - 1 = m by omega]
    have h3 := add_pow (1 : ℕ) 2 m
    rw [show (1 : ℕ) + 2 = 3 by norm_num] at h3
    simp only [Nat.cast_id, one_pow, one_mul] at h3
    rw [h3]
    have e2 : ∀ j ∈ range (m + 1), m.choose j * 2 ^ (m - j) = 2 ^ (m - j) * m.choose j := by
      intro j _
      ring
    rw [Finset.sum_congr rfl e2]

/-!
# On paper
Count triples $(x, A, B)$ with $A, B \subseteq [n]$ disjoint, $x \in A$. Choosing $|A| = k \geq 1$, then $x \in A$, then
$B \subseteq [n] \setminus A$ of size $\ell$ gives the double sum. Alternatively choose $x$ ($n$ ways), then for each of the other $n - 1$
elements decide whether it is in $A$, in $B$, or in neither ($3^{n-1}$ ways). Hence the sum is $n \cdot 3^{n-1}$.
-/
