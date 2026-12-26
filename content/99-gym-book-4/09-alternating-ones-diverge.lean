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
id: gym-book-4.alternating-ones-diverge
title: "The series 1 − 1 + 1 − 1 + ⋯ diverges"
difficulty: 2
tags: series
needs: series inequalities
---

# Intro

`partialSum a n` $= \sum_{k<n} a_k$; the series $\sum a_n$ converges to $L$ when its partial sums do (`ConvergesTo`).
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- The series $\sum_{n \ge 0} (-1)^n$ diverges. (Book, Exercise 9.3.7) -/
theorem book4_alternating_ones_diverge :
    ¬ ∃ L, ConvergesTo (partialSum (fun n => (-1 : ℝ) ^ n)) L := by
  hint (hidden := true) "The partial sums alternate: $s_{2m} = 0$ and $s_{2m+1} = 1$. Two values at distance $1$ cannot both be within $\\frac12$ of $L$."
  hint (hidden := true) "Prove both formulas together by induction on $m$, using `Finset.sum_range_succ`; then use $\\varepsilon = \\frac12$ at the indices $2N$ and $2N + 1$."
  hint (hidden := true) "Try `have hs : ∀ m, partialSum (fun n => (-1 : ℝ) ^ n) (2 * m) = 0 ∧ partialSum (fun n => (-1 : ℝ) ^ n) (2 * m + 1) = 1`."
  have hs : ∀ m, partialSum (fun n => (-1 : ℝ) ^ n) (2 * m) = 0 ∧
      partialSum (fun n => (-1 : ℝ) ^ n) (2 * m + 1) = 1 := by
    intro m
    induction m with
    | zero => simp [partialSum]
    | succ m ih =>
      unfold partialSum at *
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, ih.2,
        Finset.sum_range_succ, Finset.sum_range_succ, ih.2]
      simp [pow_succ, pow_mul]
  rintro ⟨L, hL⟩
  obtain ⟨N, hN⟩ := hL (1 / 2) (by norm_num)
  have h1 := hN (2 * N) (by omega)
  have h2 := hN (2 * N + 1) (by omega)
  rw [(hs N).1] at h1
  rw [(hs N).2] at h2
  rw [abs_lt] at h1 h2
  linarith

/-!
# On paper
Let $s_n = \sum_{k<n} (-1)^k$. By induction on $m$, $s_{2m} = 0$ and $s_{2m+1} = 1$: this holds for $m = 0$, and $s_{2m+2} = s_{2m+1} + (-1)^{2m+1} = 1 - 1 = 0$, $s_{2m+3} = 0 + (-1)^{2m+2} = 1$. Suppose $s_n \to L$. With $\varepsilon = \frac12$ there is $N$ with $|s_n - L| < \frac12$ for $n \ge N$. Then $|0 - L| < \frac12$ and $|1 - L| < \frac12$, so $1 \le |0 - L| + |L - 1| < 1$, a contradiction.
-/
