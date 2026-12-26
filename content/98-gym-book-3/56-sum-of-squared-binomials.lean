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
id: gym-book-3.sum-of-squared-binomials
title: "The sum of the squares of a row"
difficulty: 1
tags: binomial double-counting
needs: counting
---
-/

open Finset

/-- Suppose $\sum_{i=0}^{r} \binom{m}{i}\binom{p}{r-i} = \binom{m+p}{r}$ for all $m, p, r \in \mathbb{N}$ (Vandermonde's identity). Then for all $n \in \mathbb{N}$: $\sum_{k=0}^{n} \binom{n}{k}^2 = \binom{2n}{n}$. (Book, Exercise 8.E.11) -/
theorem book3_sum_of_squared_binomials (n : ℕ)
    (vand : ∀ m p r : ℕ, ∑ i ∈ range (r + 1), m.choose i * p.choose (r - i) = (m + p).choose r) :
    ∑ k ∈ range (n + 1), (n.choose k) ^ 2 = (2 * n).choose n := by
  hint (hidden := true) "Take $m = p = r = n$ in `vand`, and use $\\binom{n}{n-k} = \\binom{n}{k}$ (`Nat.choose_symm`)."
  hint (hidden := true) "Try `rw [two_mul, ← vand n n n]`."
  rw [two_mul, ← vand n n n]
  hint (hidden := true) "Compare the sums term by term: try `apply Finset.sum_congr rfl`."
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Nat.choose_symm (by omega), sq]

/-!
# On paper
Count the $n$-element subsets of a set of $2n$ people, $n$ red and $n$ blue: there are $\binom{2n}{n}$. Counting instead by the
number $k$ of red people chosen, there are $\binom{n}{k}$ ways to pick them and $\binom{n}{n-k}$ ways to pick the $n - k$ blue ones,
so $\binom{2n}{n} = \sum_{k=0}^{n} \binom{n}{k}\binom{n}{n-k} = \sum_{k=0}^{n} \binom{n}{k}^2$, using $\binom{n}{n-k} = \binom{n}{k}$.
-/
