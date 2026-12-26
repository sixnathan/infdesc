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
id: gym-book-3.alternating-weighted-row
title: "An alternating sum weighted by k"
difficulty: 2
tags: alternating-sums binomial
needs: alternating-sums
goal_form: intro hn habs
---

# Intro
The book states this for all $n$; it fails for $n = 1$ (the sum is $-1$), so we assume $n \geq 2$.
-/

open Finset

/-- Suppose $(k+1)\binom{m+1}{k+1} = (m+1)\binom{m}{k}$ for all $m, k \in \mathbb{N}$. Then for $n \geq 2$: $\sum_{k=0}^{n} (-1)^k\, k \binom{n}{k} = 0$. (Book, Exercise 8.2.4) -/
theorem book3_alternating_weighted_row (n : ℕ) :
    2 ≤ n → (∀ m k : ℕ, (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k) → (∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * k * n.choose k = 0) := by
  hint (hidden := true) "Try `intro hn habs`."
  intro hn habs
  hint (hidden := true) "`Finset.sum_range_succ' f n : ∑ i ∈ range (n + 1), f i = ∑ i ∈ range n, f (i + 1) + f 0` splits off the term $k = 0$."
  hint (hidden := true) "Write $n = m + 1$. After splitting off $k = 0$, `habs` makes each term $-(m+1)$ times a term of the alternating sum of row $m \\geq 1$; `Finset.mul_sum` and `Int.alternating_sum_range_choose` finish."
  hint (hidden := true) "Try `obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩`."
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have e : ∀ k ∈ range (m + 1), (-1 : ℤ) ^ (k + 1) * ((k + 1 : ℕ) : ℤ) * ((m + 1).choose (k + 1) : ℤ)
      = -((m + 1 : ℕ) : ℤ) * ((-1) ^ k * (m.choose k : ℤ)) := by
    intro k _
    have h' : ((k + 1 : ℕ) : ℤ) * ((m + 1).choose (k + 1) : ℤ) = ((m + 1 : ℕ) : ℤ) * (m.choose k : ℤ) := by
      exact_mod_cast habs m k
    rw [pow_succ, mul_assoc, h']
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Int.alternating_sum_range_choose]
  have : m ≠ 0 := by omega
  simp [this]

/-!
# On paper
For $k \geq 1$, $k\binom{n}{k} = n\binom{n-1}{k-1}$ (choose a $k$-subset and a leader, or the leader first). The $k = 0$ term is $0$, so
the sum is $\sum_{j=0}^{n-1} (-1)^{j+1} n \binom{n-1}{j} = -n \sum_{j=0}^{n-1} (-1)^j \binom{n-1}{j}$. Since $n - 1 \geq 1$, the
last sum is $(1 - 1)^{n-1} = 0$, so the whole sum is $0$.
-/
