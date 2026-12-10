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
title: Boss: the comparison test
new_theorems: monotone_convergence le_limit_of_monotone monotone_nat_of_le_succ
---

# Intro

**Boss level: the comparison test.** Suppose $0 \le a_k \le b_k$ for all $k$, and
$\sum b_k$ converges (to $M$). Then $\sum a_k$ converges too.

We cannot name the sum of $\sum a_k$ in advance; its existence comes from the **completeness** of
the real numbers, in the form of the monotone convergence theorem:

* `monotone_convergence s B hmono hbdd : ∃ L, ConvergesTo s L` for `hmono : ∀ n, s n ≤ s (n + 1)`
  and `hbdd : ∀ n, s n ≤ B`.

The previous level is available as `le_limit_of_monotone`. It wants an increasing sequence in
the general form `∀ m n, m ≤ n → s m ≤ s n`. To get that from the step-by-step form, use

* `monotone_nat_of_le_succ hstep hmn : s m ≤ s n` for `hstep : ∀ n, s n ≤ s (n + 1)` and
  `hmn : m ≤ n`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- **Monotone convergence theorem.** An increasing sequence of reals that is bounded above
converges. (This is the completeness of `ℝ` at work; we take it as given.) -/
theorem monotone_convergence (s : ℕ → ℝ) (B : ℝ) (hmono : ∀ n, s n ≤ s (n + 1))
    (hbdd : ∀ n, s n ≤ B) : ∃ L, ConvergesTo s L := by
  have hm : Monotone s := monotone_nat_of_le_succ hmono
  have hb : BddAbove (Set.range s) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
  have ht := tendsto_atTop_ciSup hm hb
  refine ⟨⨆ i, s i, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩

/-- An increasing sequence never exceeds its limit. (You proved this in the level *Below the
limit*.) -/
theorem le_limit_of_monotone (s : ℕ → ℝ) (L : ℝ) (hmono : ∀ m n, m ≤ n → s m ≤ s n)
    (h : ConvergesTo s L) (n : ℕ) : s n ≤ L := by
  by_contra hlt
  have hlt' : L < s n := not_le.mp hlt
  obtain ⟨N, hN⟩ := h (s n - L) (by linarith)
  have h1 := hN (max N n) (le_max_left N n)
  have h2 := hmono n (max N n) (le_max_right N n)
  rw [abs_lt] at h1
  linarith

/-- **Comparison test.** If $0 \le a_k \le b_k$ for all $k$ and $\sum b_k$ converges, then
$\sum a_k$ converges. -/
theorem series_comparison_test (a b : ℕ → ℝ) (M : ℝ) (ha : ∀ k, 0 ≤ a k) (hab : ∀ k, a k ≤ b k)
    (hb : ConvergesTo (partialSum b) M) : ∃ L, ConvergesTo (partialSum a) L := by
  hint "Plan: apply the monotone convergence theorem to the partial sums of `a`, with bound `M`."
  hint (hidden := true) "`apply monotone_convergence (partialSum a) M`"
  apply monotone_convergence (partialSum a) M
  · hint "First goal: the partial sums of `a` increase. You did this in *Non-negative terms*."
    hint (hidden := true) "`intro n`, `unfold partialSum`, `rw [Finset.sum_range_succ_comm]`, then
    use `{ha} n` and `linarith`."
    intro n
    unfold partialSum
    rw [Finset.sum_range_succ_comm]
    have := ha n
    linarith
  · hint "Second goal: every partial sum of `a` is at most `M`. Find something in between."
    hint (hidden := true) "`∑ a ≤ ∑ b ≤ M`: the first step is term-by-term comparison, the second
    is `le_limit_of_monotone` applied to the partial sums of `b`. Start with `intro n`."
    intro n
    hint "First compare the partial sums of `a` and `b`."
    hint (hidden := true) "Compare term by term with `Finset.sum_le_sum`."
    hint (hidden := true) "`have h1 : partialSum a n ≤ partialSum b n := Finset.sum_le_sum (fun k _ => {hab} k)`"
    have h1 : partialSum a n ≤ partialSum b n := Finset.sum_le_sum (fun k _ => hab k)
    hint "To use `le_limit_of_monotone` on `b`, you need its partial sums to increase. Why do they?"
    hint (hidden := true) "Because `b k ≥ a k ≥ 0`. Show it one step at a time first."
    hint (hidden := true) "`have hstep : ∀ m, partialSum b m ≤ partialSum b (m + 1) := by` …"
    have hstep : ∀ m, partialSum b m ≤ partialSum b (m + 1) := by
      hint "As in the first goal, but with `b`."
      hint (hidden := true) "`intro m`, `unfold partialSum`, `rw [Finset.sum_range_succ_comm]`, then
      `have := {ha} m`, `have := {hab} m` and `linarith`."
      intro m
      unfold partialSum
      rw [Finset.sum_range_succ_comm]
      have := ha m
      have := hab m
      linarith
    hint "`le_limit_of_monotone` wants the general form of *increasing*."
    hint (hidden := true) "Upgrade `{hstep}` with `monotone_nat_of_le_succ`."
    hint (hidden := true) "`have hmono : ∀ i j, i ≤ j → partialSum b i ≤ partialSum b j := fun i j hij => monotone_nat_of_le_succ {hstep} hij`"
    have hmono : ∀ i j, i ≤ j → partialSum b i ≤ partialSum b j :=
      fun i j hij => monotone_nat_of_le_succ hstep hij
    hint "Now the limit `M` bounds the partial sums of `b`."
    hint (hidden := true) "`have h2 := le_limit_of_monotone (partialSum b) M {hmono} {hb} n`, then
    `linarith`."
    have h2 := le_limit_of_monotone (partialSum b) M hmono hb n
    linarith

/-!
# Conclusion

You have proved the comparison test! Combined with the geometric series, it already settles many
series: for instance $\sum \frac{1}{2^k + k}$ converges, by comparison with $\sum \frac{1}{2^k}$.

The monotone convergence theorem used here is where the real numbers differ from the rationals:
over $\mathbb{Q}$, increasing bounded sequences need not converge.
-/
