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
tags: squares limits suprema
---

# Intro

`ConvergesTo a L`: for every `ε > 0` there is `N` with $|a_n - L| < ε$ for all `n ≥ N`. Useful: `Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy–Schwarz for sums), `Finset.sum_range_add`, and `Real.exists_isLUB` for suprema.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- A walker on the real line makes steps $a_0, a_1, \dots \in \mathbb{R}$; step $a_i$ costs the energy $a_i^2$. If the total energy is bounded, $\sum_{i<n} a_i^2 \le K$ for all $n$, then the position $S_n = \sum_{i<n} a_i$ grows more slowly than $\sqrt n$: $S_n^2 / n$ converges to $0$. -/
theorem gym_var_4_a_tired_walker (a : ℕ → ℝ) (K : ℝ)
    (hK : ∀ n, ∑ i ∈ Finset.range n, a i ^ 2 ≤ K) :
    ConvergesTo (fun n => (∑ i ∈ Finset.range n, a i) ^ 2 / n) 0 := by
  hint (hidden := true) "Cauchy–Schwarz alone gives $S_n^2/n ≤ K$, which is not enough. Which steps can cost much energy, and which can't?"
  hint (hidden := true) "Let $E$ be the supremum of the energies. From some $N$ on, less than $ε/4$ of energy is left. Treat the first $N$ steps and the later ones differently."
  hint (hidden := true) "With $S_n = S_N + T$: $S_n^2 ≤ 2S_N^2 + 2T^2$ and $T^2 ≤ (n - N) · ε/4$. Now $2S_N^2/n$ is small for large $n$."
  hint (hidden := true) "Try `obtain ⟨E, hE⟩ := Real.exists_isLUB (s := Set.range fun n => ∑ i ∈ Finset.range n, a i ^ 2) ⟨_, 0, rfl⟩ ⟨K, fun _ ⟨n, hn⟩ => hn ▸ hK n⟩`."
  obtain ⟨E, hE⟩ := Real.exists_isLUB (s := Set.range fun n => ∑ i ∈ Finset.range n, a i ^ 2)
    ⟨_, 0, rfl⟩ ⟨K, fun _ ⟨n, hn⟩ => hn ▸ hK n⟩
  intro ε hε
  obtain ⟨_, ⟨N, rfl⟩, hN, -⟩ := hE.exists_between (show E - ε / 4 < E by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (∑ i ∈ Finset.range N, a i) ^ 2 / (ε / 2))
  use N + M
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  have hcast : ((N + k : ℕ) : ℝ) = N + k := by push_cast; ring
  have hMn : (M : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ N + k)
  have hstart : 0 ≤ 2 * (∑ i ∈ Finset.range N, a i) ^ 2 / (ε / 2) := by positivity
  have hpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by linarith
  have hearly := (div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hM hMn)
  have hall : ∑ i ∈ Finset.range (N + k), a i ^ 2 ≤ E := hE.1 ⟨N + k, rfl⟩
  rw [Finset.sum_range_add] at hall
  have htail : ∑ i ∈ Finset.range k, a (N + i) ^ 2 ≤ ε / 4 := by linarith
  have hcs : (∑ i ∈ Finset.range k, a (N + i)) ^ 2 ≤ k * ∑ i ∈ Finset.range k, a (N + i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ => 1) (fun i => a (N + i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    exact h
  have hk : (0 : ℝ) ≤ k := by positivity
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hlate := mul_le_mul_of_nonneg_left htail hk
  show |(∑ i ∈ Finset.range (N + k), a i) ^ 2 / ((N + k : ℕ) : ℝ) - 0| < ε
  rw [sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hpos, Finset.sum_range_add]
  have hsq := sq_nonneg (∑ i ∈ Finset.range N, a i - ∑ i ∈ Finset.range k, a (N + i))
  nlinarith

/-!
# Conclusion
Synthesis: Cauchy–Schwarz controls the recent steps, and the cut at $N$ from the limits family handles the old ones. Either tool alone gives only that $S_n^2/n$ is bounded.

# On paper
The energies $E_n = \sum_{i<n} a_i^2$ are bounded by $K$; let $E = \sup_n E_n$. Let $\varepsilon > 0$. Choose $N$ with $E_N > E - \varepsilon/4$. For $n \ge N$ the energy spent after step $N$ is
$$\sum_{i=N}^{n-1} a_i^2 = E_n - E_N < \frac{\varepsilon}{4}.$$
Let $T = \sum_{i=N}^{n-1} a_i$, a sum of $n - N$ terms. By Cauchy–Schwarz $T^2 \le (n-N)\cdot\frac{\varepsilon}{4} \le \frac{\varepsilon}{4} n$. Since $(x+y)^2 \le 2x^2 + 2y^2$ (the difference is $(x-y)^2$),
$$S_n^2 = (S_N + T)^2 \le 2S_N^2 + 2T^2 \le 2S_N^2 + \frac{\varepsilon}{2} n.$$
Choose $M > \dfrac{2S_N^2}{\varepsilon/2}$. If $n \ge N + M$, then $n > 0$ and $2S_N^2 < \frac{\varepsilon}{2} n$, so $0 \le S_n^2 < \varepsilon n$ and $\left|\frac{S_n^2}{n}\right| < \varepsilon$.
-/
