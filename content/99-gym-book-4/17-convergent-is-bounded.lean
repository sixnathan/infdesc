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
id: gym-book-4.convergent-is-bounded
title: "Convergent sequences are bounded"
difficulty: 2
tags: sequences convergence
needs: series inequalities
goal_form: intro h
---

# Intro

$x_n \to L$ is `ConvergesTo x L`: for every $\varepsilon > 0$ there is $N$ with $|x_n - L| < \varepsilon$ for all $n \ge N$. The book asks whether this is true; it is.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $x_n \to L$, then there is $M$ with $|x_n| \le M$ for all $n$. (Book, Exercise 9.E.16) -/
theorem book4_convergent_is_bounded (x : ℕ → ℝ) (L : ℝ) :
    ConvergesTo x L → ∃ M, ∀ n, |x n| ≤ M := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Beyond some $N$ the terms are within $1$ of $L$, so $|x_n| \\le |L| + 1$; the finitely many earlier terms are bounded by the sum of their sizes."
  hint (hidden := true) "Take $M = |L| + 1 + \\sum_{k<N} |x_k|$. `Finset.single_le_sum` bounds one early term by the sum; `Finset.sum_nonneg` says the sum is $\\ge 0$."
  hint (hidden := true) "Try `obtain ⟨N, hN⟩ := h 1 one_pos` then `refine ⟨|L| + 1 + ∑ k ∈ Finset.range N, |x k|, ?_⟩`."
  obtain ⟨N, hN⟩ := h 1 one_pos
  refine ⟨|L| + 1 + ∑ k ∈ Finset.range N, |x k|, ?_⟩
  intro n
  have hs : 0 ≤ ∑ k ∈ Finset.range N, |x k| := Finset.sum_nonneg (fun k _ => abs_nonneg (x k))
  by_cases hn : n < N
  · have := Finset.single_le_sum (f := fun k => |x k|) (fun k _ => abs_nonneg (x k))
      (Finset.mem_range.mpr hn)
    have := abs_nonneg L
    linarith
  · have h1 := hN n (by omega)
    have h2 := abs_sub_abs_le_abs_sub (x n) L
    linarith

/-!
# On paper
With $\varepsilon = 1$ there is $N$ such that $|x_n - L| < 1$ for $n \ge N$; then $|x_n| \le |x_n - L| + |L| < |L| + 1$. Let $M = |L| + 1 + \sum_{k<N} |x_k|$. If $n \ge N$ then $|x_n| < |L| + 1 \le M$. If $n < N$, then $|x_n|$ is one of the non-negative terms of the sum, so $|x_n| \le \sum_{k<N}|x_k| \le M$. Hence $|x_n| \le M$ for all $n$.
-/
