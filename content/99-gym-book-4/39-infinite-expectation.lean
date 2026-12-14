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
difficulty: 2
tags: probability series
---

# Intro

Outcomes $n \in \mathbb{N}$ have probabilities $p_n \ge 0$ summing to $1$ (`HasSum p 1`). $X$ has finite expectation when $\sum X(n)\,p_n$ converges (`Summable`).
-/

/-- There is a probability distribution $(p_n)$ on $\mathbb{N}$ and a random variable $X$ for which $\sum_n X(n)\,p_n$ does not converge. (Book, Exercise 11.E.5) -/
theorem book4_infinite_expectation :
    ∃ (p X : ℕ → ℝ), (∀ n, 0 ≤ p n) ∧ HasSum p 1 ∧ ¬ Summable (fun n => X n * p n) := by
  hint (hidden := true) "Take $p_n = 2^{-(n+1)}$ and $X(n) = 2^n$: every term $X(n)\\,p_n$ equals $\\frac12$."
  hint (hidden := true) "`hasSum_geometric_two' 1 : HasSum (fun n => 1 / 2 / 2 ^ n) 1`; a nonzero constant is not summable: `summable_const_iff`."
  hint (hidden := true) "Try `refine ⟨fun n => 1 / 2 / 2 ^ n, fun n => 2 ^ n, fun n => by positivity, hasSum_geometric_two' 1, ?_⟩`."
  refine ⟨fun n => 1 / 2 / 2 ^ n, fun n => 2 ^ n, fun n => by positivity, hasSum_geometric_two' 1, ?_⟩
  have : (fun n : ℕ => (2 : ℝ) ^ n * (1 / 2 / 2 ^ n)) = fun _ => 1 / 2 := by
    funext n
    field_simp
  rw [this, summable_const_iff]
  norm_num

/-!
# On paper
Let $p_n = 2^{-(n+1)}$. These are non-negative and $\sum_{n\ge0} 2^{-(n+1)} = \frac12 \cdot \frac{1}{1 - \frac12} = 1$, so they form a probability distribution on $\mathbb{N}$. Let $X(n) = 2^n$. Then $X(n)\,p_n = \frac12$ for every $n$, and the partial sums $\frac{N}{2}$ are unbounded, so $\mathbb{E}[X] = \sum_n X(n)\,p_n$ diverges. So yes, a random variable can have infinite expectation.
-/
