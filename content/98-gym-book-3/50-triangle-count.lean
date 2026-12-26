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
id: gym-book-3.triangle-count
title: "Counting a triangle of pairs"
difficulty: 2
tags: double-counting
needs: counting
---

# Intro
$[n] = \{0, \dots, n-1\}$, as in the book's example; pairs $(k, i)$ with $k < n$ and $i \leq k$ are a filter of `range n ×ˢ range n`.
-/

open Finset

/-- Let $X = \{(k, i) \mid k \in [n],\ i \leq k\}$. Then $|X| = \sum_{k=0}^{n} k$. (Book, Exercise 8.2.30(a)) -/
theorem book3_triangle_count (n : ℕ) :
    ((range n ×ˢ range n).filter (fun p => p.2 ≤ p.1)).card = ∑ k ∈ range (n + 1), k := by
  hint (hidden := true) "`Finset.card_filter p s : (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0` and `Finset.sum_product s t f : ∑ x ∈ s ×ˢ t, f x = ∑ x ∈ s, ∑ y ∈ t, f (x, y)` turn the size into a double sum."
  hint (hidden := true) "Count row by row: for each $k < n$ the inner filter `(range n).filter (· ≤ k)` is `range (k + 1)`. Then $\\sum_{k<n} (k+1) = \\sum_{k \\leq n} k$ by `Finset.sum_range_succ' f n : ∑ i ∈ range (n + 1), f i = ∑ i ∈ range n, f (i + 1) + f 0`."
  hint (hidden := true) "Try `rw [Finset.card_filter, Finset.sum_product]`."
  rw [Finset.card_filter, Finset.sum_product]
  have e : ∀ k ∈ range n, ∑ i ∈ range n, (if i ≤ k then 1 else 0) = k + 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.card_filter]
    have : (range n).filter (fun i => i ≤ k) = range (k + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  rw [Finset.sum_congr rfl e, Finset.sum_range_succ' (fun k => k)]
  simp

/-!
# On paper
Partition $X$ by the first coordinate. For fixed $k \in [n]$, the pairs $(k, i)$ in $X$ have $i \in \{0, \dots, k\}$, so there are
$k + 1$ of them. By the addition principle $|X| = \sum_{k=0}^{n-1} (k + 1) = \sum_{k=1}^{n} k = \sum_{k=0}^{n} k$.
-/
