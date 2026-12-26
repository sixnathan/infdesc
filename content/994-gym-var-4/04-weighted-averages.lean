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
id: gym-var-4.weighted-averages
title: "Weighted averages"
family: The past fades
difficulty: 3
tags: limits weights
needs: series inequalities counting
goal_form: intro hw hsum hcol a L ha
---

# Intro

`ConvergesTo a L`: for every `ε > 0` there is `N` with $|a_n - L| < ε$ for all `n ≥ N`. Useful: `Finset.sum_range_add` splits a sum over `range (N + k)`, and `Finset.abs_sum_le_sum_abs` is the triangle inequality.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- For each $n$ let $w_{n,0}, \dots, w_{n,n} \ge 0$ be real weights with sum $1$, such that each single index loses its weight in the long run: $w_{n,i} \to 0$ as $n \to \infty$, for every fixed $i$. If $a_n \to L$, then also $\sum_{i=0}^{n} w_{n,i}\, a_i \to L$. -/
theorem gym_var_4_weighted_averages (w : ℕ → ℕ → ℝ) :
    (∀ n i, 0 ≤ w n i) → (∀ n, ∑ i ∈ Finset.range (n + 1), w n i = 1) → (∀ i, ConvergesTo (fun n => w n i) 0) → ∀ (a : ℕ → ℝ), ∀ L : ℝ, ConvergesTo a L → ConvergesTo (fun n => ∑ i ∈ Finset.range (n + 1), w n i * a i) L := by
  hint (hidden := true) "Try `intro hw hsum hcol a L ha`."
  intro hw hsum hcol a L ha
  hint (hidden := true) "Why may you replace $a_i$ by the distance $|a_i - L|$ here? Where is that distance small, and what helps where it is not?"
  hint (hidden := true) "As the weights add up to $1$, the error is at most $∑ w_{n,i} |a_i - L|$. Cut at the $N$ after which $|a_i - L| < ε/2$: the late part is at most $ε/2$, and the early part has a fixed number of terms, each tending to $0$."
  hint (hidden := true) "First prove by induction on `m`: for every `m` and every `δ > 0`, `∑ i ∈ Finset.range m, w n i * |a i - L| < δ` for all large `n`."
  hint (hidden := true) "Try `have past : ∀ m : ℕ, ∀ δ > 0, ∃ K : ℕ, ∀ n ≥ K, ∑ i ∈ Finset.range m, w n i * |a i - L| < δ := by`."
  have past : ∀ m : ℕ, ∀ δ > 0, ∃ K : ℕ, ∀ n ≥ K,
      ∑ i ∈ Finset.range m, w n i * |a i - L| < δ := by
    intro m
    induction m with
    | zero =>
      intro δ hδ
      exact ⟨0, fun n _ => hδ⟩
    | succ m ih =>
      intro δ hδ
      have hc : 0 < |a m - L| + 1 := by positivity
      obtain ⟨K₁, h₁⟩ := ih (δ / 2) (by positivity)
      obtain ⟨K₂, h₂⟩ := hcol m (δ / 2 / (|a m - L| + 1)) (by positivity)
      use max K₁ K₂
      intro n hn
      have b₁ := h₁ n (le_trans (le_max_left _ _) hn)
      have b₂ := (abs_lt.mp (h₂ n (le_trans (le_max_right _ _) hn))).2
      rw [sub_zero, lt_div_iff₀ hc] at b₂
      rw [Finset.sum_range_succ]
      have := hw n m
      nlinarith
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (by positivity)
  obtain ⟨K, hK⟩ := past N (ε / 2) (by positivity)
  use N + K
  intro n hn
  obtain ⟨k, hk⟩ : ∃ k, n + 1 = N + k := ⟨n + 1 - N, by omega⟩
  have hone := hsum n
  have herr : ∑ i ∈ Finset.range (n + 1), w n i * a i - L
      = ∑ i ∈ Finset.range (n + 1), w n i * (a i - L) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hone, one_mul]
  have habs : |∑ i ∈ Finset.range (n + 1), w n i * (a i - L)|
      ≤ ∑ i ∈ Finset.range (n + 1), w n i * |a i - L| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (hw n i)]
  rw [hk, Finset.sum_range_add] at hone
  rw [hk, Finset.sum_range_add, Finset.sum_range_add] at habs
  have early := hK n (by omega)
  have hearly : 0 ≤ ∑ i ∈ Finset.range N, w n i := Finset.sum_nonneg fun i _ => hw n i
  have late : ∑ i ∈ Finset.range k, w n (N + i) * |a (N + i) - L|
      ≤ (∑ i ∈ Finset.range k, w n (N + i)) * (ε / 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (le_of_lt (hN (N + i) (by omega))) (hw n _)
  show |∑ i ∈ Finset.range (n + 1), w n i * a i - L| < ε
  rw [herr, hk, Finset.sum_range_add]
  have hlate : (∑ i ∈ Finset.range k, w n (N + i)) * (ε / 2) ≤ 1 * (ε / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-!
# Conclusion
The general statement. Weights $\frac{1}{n+1}$ give ordinary averages (problem 1, for any convergent sequence); weights proportional to $2^{-(n-i)}$ give the leaking tank. What stays: the past fades because each $w_{n,i} \to 0$, the recent part is small because $a_i \to L$.

# On paper
Since $\sum_i w_{n,i} = 1$, the error is $\sum_{i \le n} w_{n,i}(a_i - L)$, whose absolute value is at most $\sum_{i\le n} w_{n,i}|a_i - L|$ as $w_{n,i} \ge 0$.

*The past fades.* For fixed $m$, $\sum_{i<m} w_{n,i}|a_i - L| \to 0$ as $n \to \infty$: it is a sum of $m$ sequences, each a constant $|a_i - L|$ times a sequence tending to $0$ (induction on $m$).

Let $\varepsilon > 0$. Choose $N$ with $|a_i - L| < \varepsilon/2$ for $i \ge N$, then $K$ with $\sum_{i<N} w_{n,i}|a_i - L| < \varepsilon/2$ for all $n \ge K$. For $n \ge N + K$,
$$\sum_{i \le n} w_{n,i}|a_i - L| = \sum_{i<N} w_{n,i}|a_i - L| + \sum_{i=N}^{n} w_{n,i}|a_i - L| < \frac{\varepsilon}{2} + \frac{\varepsilon}{2}\sum_{i=N}^{n} w_{n,i} \le \varepsilon,$$
because the weights from $N$ on add up to at most $1$. So $\sum_{i \le n} w_{n,i} a_i \to L$.
-/
