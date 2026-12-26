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
id: series.comparison-test
title: The comparison test
new_theorems: monotone_convergence le_limit_of_monotone monotone_nat_of_le_succ
goal_form: intro ha hab hb
---

# Intro

The *comparison test*. The sum of $\sum a_k$ can't be named in advance: it comes
from the *completeness* of ℝ.

```
apply monotone_convergence s B
```

leaves the goals `∀ n, s n ≤ s (n + 1)` and `∀ n, s n ≤ B`. The previous level is
`le_limit_of_monotone`; `monotone_nat_of_le_succ hstep hmn` upgrades a step-by-step increase to
`s m ≤ s n`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- Monotone convergence theorem: an increasing sequence of reals that is bounded above converges, by the completeness of `ℝ`. -/
theorem monotone_convergence (s : ℕ → ℝ) (B : ℝ) (hmono : ∀ n, s n ≤ s (n + 1))
    (hbdd : ∀ n, s n ≤ B) : ∃ L, ConvergesTo s L := by
  have hm : Monotone s := monotone_nat_of_le_succ hmono
  have hb : BddAbove (Set.range s) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
  have ht := tendsto_atTop_ciSup hm hb
  refine ⟨⨆ i, s i, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩

/-- An increasing sequence never exceeds its limit, as proved in *Below the limit*. -/
theorem le_limit_of_monotone (s : ℕ → ℝ) (L : ℝ) (hmono : ∀ m n, m ≤ n → s m ≤ s n)
    (h : ConvergesTo s L) (n : ℕ) : s n ≤ L := by
  by_contra hlt
  have hlt' : L < s n := not_le.mp hlt
  obtain ⟨N, hN⟩ := h (s n - L) (by linarith)
  have h1 := hN (max N n) (le_max_left N n)
  have h2 := hmono n (max N n) (le_max_right N n)
  rw [abs_lt] at h1
  linarith

/-- Comparison test: if $0 \le a_k \le b_k$ for all $k$ and $\sum b_k$ converges, then $\sum a_k$ converges. -/
theorem series_comparison_test (a b : ℕ → ℝ) (M : ℝ) :
    (∀ k, 0 ≤ a k) → (∀ k, a k ≤ b k) → ConvergesTo (partialSum b) M → ∃ L, ConvergesTo (partialSum a) L := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro ha hab hb`."
  intro ha hab hb
  hint "Plan: monotone convergence for the partial sums of `a`, bounded by `M`."
  hint (hidden := true) "Try `apply monotone_convergence (partialSum a) M`."
  apply monotone_convergence (partialSum a) M
  · hint "First goal: the partial sums increase, as in *Non-negative terms*."
    hint (hidden := true) "Try `intro n`, `unfold partialSum`, `rw [Finset.sum_range_succ_comm]`, `have := {ha} n`, `linarith`."
    intro n
    unfold partialSum
    rw [Finset.sum_range_succ_comm]
    have := ha n
    linarith
  · hint "Second goal: partial sums of `a` stay below `M`. What lies between?"
    hint (hidden := true) "`∑ a ≤ ∑ b ≤ M`. Try `intro n`."
    intro n
    hint "First compare the partial sums of `a` and `b`."
    hint (hidden := true) "Compare term by term with `Finset.sum_le_sum`."
    hint (hidden := true) "Try `have h1 : partialSum a n ≤ partialSum b n := Finset.sum_le_sum (fun k _ => {hab} k)`."
    have h1 : partialSum a n ≤ partialSum b n := Finset.sum_le_sum (fun k _ => hab k)
    hint "`le_limit_of_monotone` needs the partial sums of `b` to increase. Why do they?"
    hint (hidden := true) "Because `b k ≥ a k ≥ 0`. Show it step by step first."
    hint (hidden := true) "Try `have hstep : ∀ m, partialSum b m ≤ partialSum b (m + 1) := by`."
    have hstep : ∀ m, partialSum b m ≤ partialSum b (m + 1) := by
      hint "As in the first goal, but with `b`."
      hint (hidden := true) "Try `intro m`, `unfold partialSum`, `rw [Finset.sum_range_succ_comm]`, `have := {ha} m`, `have := {hab} m`, `linarith`."
      intro m
      unfold partialSum
      rw [Finset.sum_range_succ_comm]
      have := ha m
      have := hab m
      linarith
    hint "`le_limit_of_monotone` wants the general form of *increasing*."
    hint (hidden := true) "Upgrade `{hstep}` with `monotone_nat_of_le_succ`."
    hint (hidden := true) "Try `have hmono : ∀ i j, i ≤ j → partialSum b i ≤ partialSum b j := fun i j hij => monotone_nat_of_le_succ {hstep} hij`."
    have hmono : ∀ i j, i ≤ j → partialSum b i ≤ partialSum b j :=
      fun i j hij => monotone_nat_of_le_succ hstep hij
    hint "Now the limit `M` bounds the partial sums of `b`."
    hint (hidden := true) "Try `have h2 := le_limit_of_monotone (partialSum b) M {hmono} {hb} n`, then `linarith`."
    have h2 := le_limit_of_monotone (partialSum b) M hmono hb n
    linarith

/-!
# Conclusion

Over $\mathbb{Q}$, increasing bounded sequences need not converge. The comparison test rests on
the completeness of the reals.

# On paper
Write $s_n$ and $t_n$ for the partial sums of $\sum a_k$ and $\sum b_k$. Since $s_{n+1} = s_n + a_n$ and $a_n \ge 0$, the sequence $(s_n)$ is increasing. We show it is bounded above by $M$. Since $b_k \ge a_k \ge 0$, the sequence $(t_n)$ is also increasing, and it converges to $M$, so $t_n \le M$ for all $n$ by the previous level. Comparing term by term, $s_n \le t_n \le M$. By the monotone convergence theorem, $(s_n)$ converges, so $\sum a_k$ converges.
-/
