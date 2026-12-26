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
id: gym-var-4.a-tired-walker
title: "A tired walker"
family: Squares are never negative
difficulty: 3
tags: limits completeness squares
needs: series inequalities counting
goal_form: intro hK hcs
---

# Intro

`ConvergesTo a L`: for every `ε > 0` there is `N` with $|a_n - L| < ε$ for all `n ≥ N`. `monotone_convergence` and `le_limit_of_monotone` from the Series world are available, and Cauchy–Schwarz for sums is the hypothesis `hcs`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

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

/-- A walker on the real line makes steps $a_0, a_1, \dots \in \mathbb{R}$; step $a_i$ costs the energy $a_i^2$. If the total energy is bounded, $\sum_{i<n} a_i^2 \le K$ for all $n$, then the position $S_n = \sum_{i<n} a_i$ grows more slowly than $\sqrt n$: $S_n^2 / n$ converges to $0$. -/
theorem gym_var_4_a_tired_walker (a : ℕ → ℝ) (K : ℝ) :
    (∀ n, ∑ i ∈ Finset.range n, a i ^ 2 ≤ K) → (∀ (b : ℕ → ℝ) (k : ℕ), (∑ i ∈ Finset.range k, b i) ^ 2 ≤ k * ∑ i ∈ Finset.range k, b i ^ 2) → ConvergesTo (fun n => (∑ i ∈ Finset.range n, a i) ^ 2 / n) 0 := by
  hint (hidden := true) "Try `intro hK hcs`."
  intro hK hcs
  hint (hidden := true) "Cauchy–Schwarz alone gives $S_n^2/n ≤ K$, which is not enough. Which steps can cost much energy, and which can't? Useful: `Finset.sum_range_add f n m : ∑ x ∈ Finset.range (n + m), f x = ∑ x ∈ Finset.range n, f x + ∑ x ∈ Finset.range m, f (n + x)`."
  hint (hidden := true) "The energies $E_n$ increase and are bounded, so they converge to some $E$. From some $N$ on, less than $ε/4$ of energy is left. Treat the first $N$ steps and the later ones differently."
  hint (hidden := true) "With $S_n = S_N + T$: $S_n^2 ≤ 2S_N^2 + 2T^2$ and $T^2 ≤ (n - N) · ε/4$. Now $2S_N^2/n$ is small for large $n$."
  hint (hidden := true) "Try `have hstep : ∀ n, ∑ i ∈ Finset.range n, a i ^ 2 ≤ ∑ i ∈ Finset.range (n + 1), a i ^ 2`, then `obtain ⟨E, hE⟩ := monotone_convergence (fun n => ∑ i ∈ Finset.range n, a i ^ 2) K hstep hK`."
  have hstep : ∀ n, ∑ i ∈ Finset.range n, a i ^ 2 ≤ ∑ i ∈ Finset.range (n + 1), a i ^ 2 := by
    intro n
    rw [Finset.sum_range_succ_comm]
    have := sq_nonneg (a n)
    linarith
  obtain ⟨E, hE⟩ := monotone_convergence (fun n => ∑ i ∈ Finset.range n, a i ^ 2) K hstep hK
  have hmono : ∀ m n, m ≤ n → ∑ i ∈ Finset.range m, a i ^ 2 ≤ ∑ i ∈ Finset.range n, a i ^ 2 :=
    fun m n hmn => monotone_nat_of_le_succ hstep hmn
  have hle := le_limit_of_monotone (fun n => ∑ i ∈ Finset.range n, a i ^ 2) E hmono hE
  intro ε hε
  obtain ⟨N, hN⟩ := hE (ε / 4) (by positivity)
  have hNE : |∑ i ∈ Finset.range N, a i ^ 2 - E| < ε / 4 := hN N (by omega)
  rw [abs_lt] at hNE
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (∑ i ∈ Finset.range N, a i) ^ 2 / (ε / 2))
  use N + M
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  have hcast : ((N + k : ℕ) : ℝ) = N + k := by push_cast; ring
  have hMn : (M : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ N + k)
  have hstart : 0 ≤ 2 * (∑ i ∈ Finset.range N, a i) ^ 2 / (ε / 2) := by positivity
  have hpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by linarith
  have hearly : 2 * (∑ i ∈ Finset.range N, a i) ^ 2 / (ε / 2) < ((N + k : ℕ) : ℝ) := by linarith
  rw [div_lt_iff₀ (by positivity)] at hearly
  have hall : ∑ i ∈ Finset.range (N + k), a i ^ 2 ≤ E := hle (N + k)
  rw [Finset.sum_range_add] at hall
  have htail : ∑ i ∈ Finset.range k, a (N + i) ^ 2 ≤ ε / 4 := by linarith
  have hcs' := hcs (fun i => a (N + i)) k
  have hk : (0 : ℝ) ≤ k := by positivity
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hlate : (k : ℝ) * ∑ i ∈ Finset.range k, a (N + i) ^ 2 ≤ k * (ε / 4) := by gcongr
  show |(∑ i ∈ Finset.range (N + k), a i) ^ 2 / ((N + k : ℕ) : ℝ) - 0| < ε
  rw [sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hpos, Finset.sum_range_add]
  have hsq := sq_nonneg (∑ i ∈ Finset.range N, a i - ∑ i ∈ Finset.range k, a (N + i))
  nlinarith

/-!
# Conclusion
Synthesis: Cauchy–Schwarz controls the recent steps, and the cut at $N$ from the limits family handles the old ones. Either tool alone gives only that $S_n^2/n$ is bounded.

# On paper
The energies $E_n = \sum_{i<n} a_i^2$ increase, since $E_{n+1} = E_n + a_n^2$, and they are bounded by $K$. By the monotone convergence theorem they converge to some $E$, and $E_n \le E$ for all $n$. Let $\varepsilon > 0$. Choose $N$ with $|E_N - E| < \varepsilon/4$. For $n \ge N$ the energy spent after step $N$ is
$$\sum_{i=N}^{n-1} a_i^2 = E_n - E_N \le E - E_N < \frac{\varepsilon}{4}.$$
Let $T = \sum_{i=N}^{n-1} a_i$, a sum of $n - N$ terms. By Cauchy–Schwarz $T^2 \le (n-N)\cdot\frac{\varepsilon}{4} \le \frac{\varepsilon}{4} n$. Since $(x+y)^2 \le 2x^2 + 2y^2$ (the difference is $(x-y)^2$),
$$S_n^2 = (S_N + T)^2 \le 2S_N^2 + 2T^2 \le 2S_N^2 + \frac{\varepsilon}{2} n.$$
Choose $M > \dfrac{2S_N^2}{\varepsilon/2}$. If $n \ge N + M$, then $n > 0$ and $2S_N^2 < \frac{\varepsilon}{2} n$, so $0 \le S_n^2 < \varepsilon n$ and $\left|\frac{S_n^2}{n}\right| < \varepsilon$.
-/
