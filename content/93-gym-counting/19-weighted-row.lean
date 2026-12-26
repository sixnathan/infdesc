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
id: gym-counting.weighted-row
title: A weighted row of Pascal's triangle
difficulty: 2
tags: binomial
needs: counting
goal_form: intro hc n
---
-/

open Finset

/-- Using $(k+1)\binom{n+1}{k+1} = (n+1)\binom{n}{k}$ for all $n, k$: for all $n$, $\sum_{k=0}^{n+1} k\binom{n+1}{k} = (n+1)\,2^n$. -/
theorem gym_weighted_row :
    (∀ n k : ℕ, (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k) → ∀ n : ℕ, (∑ k ∈ range (n + 2), k * (n + 1).choose k = (n + 1) * 2 ^ n) := by
  hint (hidden := true) "Try `intro hc n`."
  intro hc n
  hint (hidden := true) "Drop the $k = 0$ term and shift the index, then rewrite each $(k+1)\\binom{n+1}{k+1}$ with `hc` and use $\\sum_k \\binom{n}{k} = 2^n$. The shift: `Finset.sum_range_succ' f n : ∑ i ∈ range (n + 1), f i = ∑ i ∈ range n, f (i + 1) + f 0`."
  hint (hidden := true) "`Nat.sum_range_choose` (backwards) and `Finset.mul_sum` bring the right side to a sum; then `Finset.sum_congr rfl` and `hc`."
  hint (hidden := true) "Try `rw [sum_range_succ', zero_mul, add_zero, ← Nat.sum_range_choose, mul_sum]`."
  rw [sum_range_succ', zero_mul, add_zero, ← Nat.sum_range_choose, mul_sum]
  apply sum_congr rfl
  intro k _
  exact hc n k

/-!
# On paper
Count pairs (committee $C$, chair $c \in C$) with $C$ any subset of an $(n+1)$-set. Grouping by
$|C| = k$ gives $\sum_k k\binom{n+1}{k}$. Choosing the chair first ($n+1$ ways) and then any subset
of the other $n$ people as the rest of the committee gives $(n+1)2^n$. Algebraically, the $k=0$ term
vanishes and $(k+1)\binom{n+1}{k+1} = (n+1)\binom{n}{k}$, so the sum is
$(n+1)\sum_{k=0}^{n}\binom{n}{k} = (n+1)2^n$.
-/
