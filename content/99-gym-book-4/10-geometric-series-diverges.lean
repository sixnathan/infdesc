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
id: gym-book-4.geometric-series-diverges
title: "Geometric series with ratio at least 1 in size"
difficulty: 2
tags: series
needs: series inequalities
goal_form: intro hr
---

# Intro

`partialSum a n` $= \sum_{k<n} a_k$; the series $\sum a_n$ converges to $L$ when its partial sums do (`ConvergesTo`).
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- If $r \notin (-1, 1)$, that is $|r| \ge 1$, then the series $\sum_{n \ge 0} r^n$ diverges. (Book, Exercise 9.3.9) -/
theorem book4_geometric_series_diverges (r : ℝ) :
    1 ≤ |r| → (¬ ∃ L, ConvergesTo (partialSum (fun n => r ^ n)) L) := by
  hint (hidden := true) "Try `intro hr`."
  intro hr
  hint (hidden := true) "Consecutive partial sums differ by $r^N$, which has size at least $1$; if both were within $\\frac12$ of $L$ they would differ by less than $1$."
  hint (hidden := true) "`s (N + 1) - s N = r ^ N` by `Finset.sum_range_succ`; `abs_pow` and `one_le_pow₀ hr` give $1 \\le |r^N|$; `abs_sub_le` goes through $L$."
  hint (hidden := true) "Try `rintro ⟨L, hL⟩` then `obtain ⟨N, hN⟩ := hL (1 / 2) (by norm_num)`."
  rintro ⟨L, hL⟩
  obtain ⟨N, hN⟩ := hL (1 / 2) (by norm_num)
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (by omega)
  have hstep : partialSum (fun n => r ^ n) (N + 1) - partialSum (fun n => r ^ n) N = r ^ N := by
    unfold partialSum
    rw [Finset.sum_range_succ]
    ring
  have hbig : 1 ≤ |r ^ N| := by
    rw [abs_pow]
    exact one_le_pow₀ hr
  have := abs_sub_le (partialSum (fun n => r ^ n) (N + 1)) L (partialSum (fun n => r ^ n) N)
  rw [hstep, abs_sub_comm L] at this
  linarith

/-!
# On paper
Let $s_n = \sum_{k<n} r^k$ and suppose $s_n \to L$. Take $\varepsilon = \frac12$: there is $N$ with $|s_n - L| < \frac12$ for $n \ge N$. Now $s_{N+1} - s_N = r^N$, and $|r^N| = |r|^N \ge 1$ because $|r| \ge 1$. But
$$|r^N| = |s_{N+1} - s_N| \le |s_{N+1} - L| + |L - s_N| < \tfrac12 + \tfrac12 = 1,$$
a contradiction. Hence the series diverges.
-/
