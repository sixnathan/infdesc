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
tags: binomial double-counting
needs: counting
goal_form: intro habs hbin
---
-/

open Finset

/-- Suppose $(k+1)\binom{m+1}{k+1} = (m+1)\binom{m}{k}$ and $\sum_{k=0}^{m} \binom{m}{k} 2^{m-k} = 3^m$ for all $m, k \in \mathbb{N}$. Then for all $n \in \mathbb{N}$: $\sum_{k=0}^{n} \sum_{\ell=0}^{n-k} k\binom{n}{k}\binom{n-k}{\ell} = n \cdot 3^{n-1}$. The book's sum starts at $k = 1$; the term $k = 0$ is $0$. (Book, Exercise 8.E.14) -/
theorem book3_double_sum_power_of_three (n : ℕ) :
    (∀ m k : ℕ, (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k) → (∀ m : ℕ, ∑ k ∈ range (m + 1), m.choose k * 2 ^ (m - k) = 3 ^ m) → (∑ k ∈ range (n + 1), ∑ l ∈ range (n - k + 1), k * n.choose k * (n - k).choose l = n * 3 ^ (n - 1)) := by
  hint (hidden := true) "Try `intro habs hbin`."
  intro habs hbin
  hint (hidden := true) "`Finset.sum_range_succ' f n : ∑ i ∈ range (n + 1), f i = ∑ i ∈ range n, f (i + 1) + f 0` splits off the term $k = 0$."
  hint (hidden := true) "The inner sum is $k\\binom{n}{k}2^{n-k}$ (`Finset.mul_sum`, `Nat.sum_range_choose`). For $n = m + 1$, split off $k = 0$; then `habs` makes the sum $(m+1)$ times the sum in `hbin`."
  hint (hidden := true) "Try `have inner : ∀ k ∈ range (n + 1), ∑ l ∈ range (n - k + 1), k * n.choose k * (n - k).choose l = k * n.choose k * 2 ^ (n - k) := by`."
  have inner : ∀ k ∈ range (n + 1), ∑ l ∈ range (n - k + 1), k * n.choose k * (n - k).choose l
      = k * n.choose k * 2 ^ (n - k) := by
    intro k _
    rw [← Finset.mul_sum, Nat.sum_range_choose]
  rw [Finset.sum_congr rfl inner]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    have e : ∀ j ∈ range (m + 1), (j + 1) * (m + 1).choose (j + 1) * 2 ^ (m + 1 - (j + 1))
        = (m + 1) * (m.choose j * 2 ^ (m - j)) := by
      intro j _
      rw [habs m j, show m + 1 - (j + 1) = m - j by omega]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hbin m, show m + 1 - 1 = m by omega]
    simp

/-!
# On paper
Count triples $(x, A, B)$ with $A, B \subseteq [n]$ disjoint, $x \in A$. Choosing $|A| = k$, then $x \in A$, then
$B \subseteq [n] \setminus A$ of size $\ell$ gives the double sum. Alternatively choose $x$ ($n$ ways), then for each of the other $n - 1$
elements decide whether it is in $A$, in $B$, or in neither ($3^{n-1}$ ways). Hence the sum is $n \cdot 3^{n-1}$.
-/
