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
id: gym-book-3.diagonal-sum
title: "A diagonal sum in Pascal’s triangle"
difficulty: 3
tags: binomial combinatorics
needs: counting
goal_form: intro h
---
-/

open Finset

/-- For $k \leq n$: $\sum_{j=0}^{k} \binom{n-j}{k-j} = \binom{n+1}{k}$. (Book, Exercise 8.E.13) -/
theorem book3_diagonal_sum (n k : ℕ) :
    k ≤ n → (∑ j ∈ range (k + 1), (n - j).choose (k - j) = (n + 1).choose k) := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Put $m = n - k$ and $i = k - j$: the sum is $\\sum_{i=0}^{k} \\binom{m+i}{i}$. Prove $\\sum_{i=0}^{k} \\binom{m+i}{i} = \\binom{m+k+1}{k}$ by induction on $k$ with Pascal's rule."
  hint (hidden := true) "Write `n = m + k`; prove the identity as `par`, then `Finset.sum_range_reflect` reverses the sum, and `omega` simplifies the indices."
  hint (hidden := true) "Try `obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩`."
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  have par : ∀ k, ∑ i ∈ range (k + 1), (m + i).choose i = (m + k + 1).choose k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show m + (k + 1) + 1 = (m + k + 1) + 1 by ring,
        Nat.choose_succ_succ', show m + (k + 1) = m + k + 1 by ring, add_comm]
  rw [← Finset.sum_range_reflect, ← par k]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [show m + k - (k + 1 - 1 - j) = m + j by omega, show k - (k + 1 - 1 - j) = j by omega]

/-!
# On paper
Let $m = n - k$ and substitute $i = k - j$: the sum becomes $\sum_{i=0}^{k} \binom{m+i}{i}$. We show by induction on $k$ that
this equals $\binom{m+k+1}{k}$. For $k = 0$ both sides are $1$. If it holds for $k$, then adding the term $\binom{m+k+1}{k+1}$ gives
$\binom{m+k+1}{k} + \binom{m+k+1}{k+1} = \binom{m+k+2}{k+1}$ by Pascal's rule. With $m + k + 1 = n + 1$ this is the claim.
-/
