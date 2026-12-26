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
id: gym-book-4.constant-series
title: "A constant series converges only if it is zero"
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

/-- For $a \in \mathbb{R}$, the series $\sum_{n \ge 0} a$ converges if and only if $a = 0$. (Book, Exercise 9.3.25) -/
theorem book4_constant_series (a : ℝ) : (∃ L, ConvergesTo (partialSum (fun _ => a)) L) ↔ a = 0 := by
  hint (hidden := true) "The $n$th partial sum is $na$. If $a \\ne 0$ then $|na|$ is eventually larger than $|L| + 1$."
  hint (hidden := true) "`simp [partialSum]` computes the partial sums; `exists_nat_gt ((|L| + 1) / |a|)`, `abs_mul` and `Nat.abs_cast` handle the size of $na$."
  hint (hidden := true) "Try `have hs : ∀ n, partialSum (fun _ => a) n = n * a := by intro n; simp [partialSum]`."
  have hs : ∀ n, partialSum (fun _ => a) n = n * a := by
    intro n
    simp [partialSum]
  constructor
  · rintro ⟨L, hL⟩
    by_contra ha
    have hpos : 0 < |a| := abs_pos.mpr ha
    obtain ⟨N, hN⟩ := hL 1 one_pos
    obtain ⟨m, hm⟩ := exists_nat_gt ((|L| + 1) / |a|)
    rw [div_lt_iff₀ hpos] at hm
    have h := hN (m + N) (by omega)
    rw [hs] at h
    have h2 := abs_sub_abs_le_abs_sub (((m + N : ℕ) : ℝ) * a) L
    rw [abs_mul, Nat.abs_cast] at h2
    have h3 : (m : ℝ) * |a| ≤ ((m + N : ℕ) : ℝ) * |a| := by
      gcongr
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    linarith
  · rintro rfl
    refine ⟨0, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
    rw [hs, mul_zero, sub_self, abs_zero]
    exact hε

/-!
# On paper
The $n$th partial sum is $s_n = na$. If $a = 0$, every partial sum is $0$, so the series converges (to $0$). Conversely suppose $s_n \to L$ and $a \ne 0$. With $\varepsilon = 1$ there is $N$ such that $|na - L| < 1$ for $n \ge N$, so $n|a| \le |na - L| + |L| < |L| + 1$. Choose $m$ with $m|a| > |L| + 1$ and put $n = m + N$: then $n|a| \ge m|a| > |L| + 1$, a contradiction. So $a = 0$.
-/
