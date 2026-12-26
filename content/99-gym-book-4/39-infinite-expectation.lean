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
id: gym-book-4.infinite-expectation
title: "A random variable with infinite expectation"
difficulty: 3
tags: series probability
needs: series inequalities
---

# Intro

Outcomes $n \in \mathbb{N}$ have probabilities $p_n \ge 0$ whose series converges to $1$. $X$ has finite expectation when the series $\sum X(n)\,p_n$ converges.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- There is a probability distribution $(p_n)$ on $\mathbb{N}$ and a random variable $X$ for which $\sum_n X(n)\,p_n$ does not converge. (Book, Exercise 11.E.5) -/
theorem book4_infinite_expectation :
    ∃ (p X : ℕ → ℝ), (∀ n, 0 ≤ p n) ∧ ConvergesTo (partialSum p) 1 ∧
      ¬ ∃ L, ConvergesTo (partialSum (fun n => X n * p n)) L := by
  hint (hidden := true) "Take $p_n = \\left(\\frac12\\right)^{n+1}$ and $X(n) = 1 / p_n$, so that every term $X(n)\\,p_n$ is $1$."
  hint (hidden := true) "Prove the partial sums by induction: $1 - \\left(\\frac12\\right)^n$ for $p$, and $n$ for $X p$. The first converges as in *The geometric series*; for the second, compare the partial sums at $N$ and $N + 2$."
  hint (hidden := true) "Try `refine ⟨fun n => (1 / 2) ^ (n + 1), fun n => 1 / (1 / 2) ^ (n + 1), ?_, ?_, ?_⟩`."
  refine ⟨fun n => (1 / 2) ^ (n + 1), fun n => 1 / (1 / 2) ^ (n + 1), ?_, ?_, ?_⟩
  · intro n
    positivity
  · have hsum : ∀ n, partialSum (fun n => (1 / 2 : ℝ) ^ (n + 1)) n = 1 - (1 / 2) ^ n := by
      intro n
      induction n with
      | zero =>
        unfold partialSum
        rw [Finset.range_zero, Finset.sum_empty]
        norm_num
      | succ n ih =>
        unfold partialSum at ih ⊢
        rw [Finset.sum_range_succ_comm, ih]
        ring
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    use N
    intro n hn
    rw [hsum n]
    have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
    rw [abs_lt]
    constructor
    · linarith
    · linarith
  · rintro ⟨L, hL⟩
    have hterm : (fun n : ℕ => 1 / (1 / 2 : ℝ) ^ (n + 1) * (1 / 2) ^ (n + 1)) = fun _ => 1 := by
      funext n
      field_simp
    have hsum : ∀ n, partialSum (fun _ => (1 : ℝ)) n = n := by
      intro n
      induction n with
      | zero =>
        unfold partialSum
        rw [Finset.range_zero, Finset.sum_empty]
        norm_num
      | succ n ih =>
        unfold partialSum at ih ⊢
        rw [Finset.sum_range_succ_comm, ih]
        push_cast
        ring
    rw [hterm] at hL
    obtain ⟨N, hN⟩ := hL 1 one_pos
    have h1 := hN N (by omega)
    have h2 := hN (N + 2) (by omega)
    rw [hsum] at h1 h2
    rw [abs_lt] at h1 h2
    push_cast at h2
    linarith

/-!
# On paper
Let $p_n = 2^{-(n+1)} \ge 0$. By induction, $\sum_{k<n} p_k = 1 - 2^{-n}$: the empty sum is $0 = 1 - 1$, and $1 - 2^{-n} + 2^{-(n+1)} = 1 - 2^{-(n+1)}$. Since $2^{-n} \to 0$, the partial sums tend to $1$, so $(p_n)$ is a probability distribution on $\mathbb{N}$.

Let $X(n) = 1/p_n = 2^{n+1}$. Then $X(n)\,p_n = 1$ for every $n$, and the $n$th partial sum of $\sum X(n)\,p_n$ is $n$. If these tended to $L$, then for some $N$ both $|N - L| < 1$ and $|N + 2 - L| < 1$, so $2 = (N + 2 - L) - (N - L) < 2$, a contradiction. So $\mathbb{E}[X]$ is infinite.
-/
