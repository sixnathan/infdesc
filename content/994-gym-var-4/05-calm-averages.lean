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
id: gym-var-4.calm-averages
title: "Calm averages"
family: The past fades
difficulty: 3
tags: limits counterexamples
needs: series inequalities
---

# Intro

`ConvergesTo a L`: for every `ε > 0` there is `N` with $|a_n - L| < ε$ for all `n ≥ N`. If the averages of a sequence settle down, must the sequence be at least bounded?
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- It is *not* true that every real sequence $(a_n)$ whose averages $\frac1n \sum_{i=0}^{n-1} a_i$ converge to $0$ is bounded. -/
theorem gym_var_4_calm_averages :
    ¬ ∀ a : ℕ → ℝ, ConvergesTo (fun n => (∑ i ∈ Finset.range n, a i) / n) 0 →
      ∃ C, ∀ n, |a n| ≤ C := by
  hint (hidden := true) "How can large terms be prevented from moving the average much?"
  hint (hidden := true) "Let each large term be cancelled by the next one. The sum is then only ever as large as one term, so the terms may grow, as long as they grow more slowly than $n$."
  hint (hidden := true) "Take $a_{2m} = ⌊√m⌋$ and $a_{2m+1} = -⌊√m⌋$ (`Nat.sqrt`). The sum of the first $2m$ terms is $0$, that of the first $2m + 1$ terms is $⌊√m⌋$. So $|S_n|^2 ≤ n$."
  hint (hidden := true) "Try `intro h`, then `obtain ⟨a, ev, od⟩ : ∃ a : ℕ → ℝ, (∀ m, a (2 * m) = Nat.sqrt m) ∧ ∀ m, a (2 * m + 1) = -Nat.sqrt m := by`."
  intro h
  obtain ⟨a, ev, od⟩ : ∃ a : ℕ → ℝ, (∀ m, a (2 * m) = Nat.sqrt m) ∧
      ∀ m, a (2 * m + 1) = -Nat.sqrt m := by
    refine ⟨fun n => if n % 2 = 0 then (Nat.sqrt (n / 2) : ℝ) else -(Nat.sqrt (n / 2) : ℝ),
      fun m => ?_, fun m => ?_⟩
    · show (if 2 * m % 2 = 0 then (Nat.sqrt (2 * m / 2) : ℝ) else _) = _
      rw [ite_eq_left (by omega), show 2 * m / 2 = m by omega]
    · show (if (2 * m + 1) % 2 = 0 then _ else -(Nat.sqrt ((2 * m + 1) / 2) : ℝ)) = _
      rw [ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega]
  have even_sum : ∀ m : ℕ, ∑ i ∈ Finset.range (2 * m), a i = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, ev, od]
      ring
  have sq_le : ∀ n : ℕ, (∑ i ∈ Finset.range n, a i) ^ 2 ≤ n := by
    intro n
    obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · rw [even_sum, zero_pow two_ne_zero]
      exact Nat.cast_nonneg _
    · rw [Finset.sum_range_succ, even_sum, ev, zero_add]
      have h1 : Nat.sqrt m ^ 2 ≤ 2 * m + 1 := le_trans (Nat.sqrt_le' m) (by omega)
      exact_mod_cast h1
  have calm : ConvergesTo (fun n => (∑ i ∈ Finset.range n, a i) / n) 0 := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
    use N
    intro n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hε2 : 0 < 1 / ε ^ 2 := by positivity
    have hpos : (0 : ℝ) < n := by linarith
    have hbig : 1 < n * ε ^ 2 := (div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hN hNn)
    rw [sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
    refine abs_lt_of_sq_lt_sq (lt_of_le_of_lt (sq_le n) ?_) (by positivity)
    nlinarith
  obtain ⟨C, hC⟩ := h a calm
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hb := hC (2 * (k * k))
  rw [ev, Nat.sqrt_eq, Nat.abs_cast] at hb
  linarith

/-!
# Conclusion
The converse fails badly: calm averages don't even give a bounded sequence. Averaging forgets the past, and it also forgets everything that cancels. Compare the theorem before: smallness of terms passes to averages, never back.

# On paper
Let $s_m = \lfloor \sqrt m \rfloor$ and define $a_{2m} = s_m$, $a_{2m+1} = -s_m$.

*Not bounded.* $a_{2k^2} = k$ for every $k \in \mathbb{N}$, so no $C$ bounds all $|a_n|$.

*The averages tend to $0$.* Let $S_n = \sum_{i<n} a_i$. The terms cancel in pairs $a_{2m} + a_{2m+1} = 0$, so $S_{2m} = 0$ (induction on $m$), and $S_{2m+1} = S_{2m} + a_{2m} = s_m$. As $s_m^2 \le m$, in both cases $S_n^2 \le n$.

Let $\varepsilon > 0$ and choose $N > 1/\varepsilon^2$. For $n \ge N$ we have $n\varepsilon^2 > 1$ and $n > 0$, hence
$$S_n^2 \le n < n \cdot n\varepsilon^2 = (\varepsilon n)^2,$$
so $|S_n| < \varepsilon n$, that is $|S_n/n| < \varepsilon$. Thus the averages converge to $0$, while $(a_n)$ is unbounded, which refutes the claim.
-/
