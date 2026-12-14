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
difficulty: 3
tags: combinatorics binomial double-counting
---
-/

open Finset

/-- For all $n \in \mathbb{N}$: $\sum_{k=0}^{n} \binom{n}{k}^2 = \binom{2n}{n}$. (Book, Exercise 8.E.11) -/
theorem book3_sum_of_squared_binomials (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k) ^ 2 = (2 * n).choose n := by
  hint (hidden := true) "Vandermonde: $\\sum_{i + j = r} \\binom{m}{i}\\binom{p}{j} = \\binom{m+p}{r}$ (choose $r$ people from $m$ women and $p$ men). Prove it by induction on $m$ using Pascal's rule, then take $m = p = r = n$ and $\\binom{n}{n-k} = \\binom{n}{k}$."
  hint (hidden := true) "State Vandermonde over `antidiagonal r`; `Finset.Nat.sum_antidiagonal_succ` peels off the pair `(0, r + 1)`, and `Finset.Nat.sum_antidiagonal_eq_sum_range_succ` converts back to a sum over `range`. `Nat.choose_symm` at the end."
  hint (hidden := true) "Try `have vand : ∀ m p r : ℕ, ∑ ij ∈ antidiagonal r, m.choose ij.1 * p.choose ij.2 = (m + p).choose r := by`."
  have vand : ∀ m p r : ℕ, ∑ ij ∈ antidiagonal r, m.choose ij.1 * p.choose ij.2 = (m + p).choose r := by
    intro m p
    induction m with
    | zero =>
      intro r
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (0 : ℕ).choose i * p.choose j),
        Finset.sum_range_succ']
      simp
    | succ m ih =>
      intro r
      cases r with
      | zero => simp
      | succ r =>
        rw [Finset.Nat.sum_antidiagonal_succ]
        simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib]
        rw [ih r, show m + 1 + p = (m + p) + 1 by ring, Nat.choose_succ_succ', ← ih (r + 1),
          Finset.Nat.sum_antidiagonal_succ]
        simp only [Nat.choose_zero_right]
        ring
  rw [two_mul, ← vand n n n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i * n.choose j)]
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
