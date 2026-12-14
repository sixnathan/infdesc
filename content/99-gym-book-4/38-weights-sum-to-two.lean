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
id: gym-book-4.weights-sum-to-two
title: "Weights that are not a probability measure"
difficulty: 2
tags: probability series
---

# Intro

$P(A) = \sum_{n \in A} 2^{-n}$ would need $P(\mathbb{N}) = 1$. We show the total weight is not $1$ (it is $2$).
-/

/-- $\displaystyle\sum_{n \ge 0} 2^{-n} \ne 1$, so $A \mapsto \sum_{n \in A} 2^{-n}$ is not a probability measure on $\mathbb{N}$. (Book, Exercise 11.E.2) -/
theorem book4_weights_sum_to_two : ¬ (∑' n : ℕ, ((2 : ℝ) ^ n)⁻¹ = 1) := by
  hint (hidden := true) "This is a geometric series with ratio $\\frac12$; its sum is $2$."
  hint (hidden := true) "`tsum_geometric_two : ∑' n, ((1:ℝ) / 2) ^ n = 2`; `one_div` and `inv_pow` match its form to ours."
  hint (hidden := true) "Try `have h := tsum_geometric_two` then `simp only [one_div, inv_pow] at h`."
  have h := tsum_geometric_two
  simp only [one_div, inv_pow] at h
  rw [h]
  norm_num

/-!
# On paper
The weights form a geometric series with ratio $\frac12$:
$$\sum_{n \ge 0} 2^{-n} = \frac{1}{1 - \frac12} = 2.$$
A probability measure must give the whole sample space probability $1$, but here $P(\mathbb{N}) = 2$. So the statement is false.
-/
