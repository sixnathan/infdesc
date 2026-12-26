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
id: gym-book-4.power-diverges
title: "Powers of a large ratio diverge"
difficulty: 3
tags: sequences convergence
needs: convergence inequalities
goal_form: intro hr
---

# Intro

$x_n \to L$ is `ConvergesTo x L`: for every $\varepsilon > 0$ there is $N$ with $|x_n - L| < \varepsilon$ for all $n \ge N$.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $|r| > 1$ then the sequence $(r^n)$ diverges. (Book, Exercise 9.2.24) -/
theorem book4_power_diverges (r : ℝ) :
    1 < |r| → (¬ ∃ L, ConvergesTo (fun n => r ^ n) L) := by
  hint (hidden := true) "Try `intro hr`."
  intro hr
  hint (hidden := true) "A convergent sequence is eventually within $1$ of its limit, so eventually $|r^n| < |L| + 1$. Bernoulli: $|r|^n \\ge 1 + n(|r| - 1)$, which is unbounded."
  hint (hidden := true) "`one_add_mul_le_pow (a := |r| - 1)` is Bernoulli's inequality; `abs_pow` and `exists_nat_gt ((|L| + 1) / (|r| - 1))` give a large index."
  hint (hidden := true) "Try `rintro ⟨L, h⟩` then `obtain ⟨N, hN⟩ := h 1 one_pos`."
  rintro ⟨L, h⟩
  obtain ⟨N, hN⟩ := h 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt ((|L| + 1) / (|r| - 1))
  have hd : 0 < |r| - 1 := by linarith
  have hm' : |L| + 1 < m * (|r| - 1) := by
    rw [div_lt_iff₀ hd] at hm
    exact hm
  have hn := hN (m + N) (by omega)
  have hb := one_add_mul_le_pow (a := |r| - 1) (by linarith) (m + N)
  rw [show 1 + (|r| - 1) = |r| by ring, ← abs_pow] at hb
  have hmN : (m : ℝ) * (|r| - 1) ≤ ((m + N : ℕ) : ℝ) * (|r| - 1) := by
    gcongr
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have := abs_sub_abs_le_abs_sub (r ^ (m + N)) L
  linarith

/-!
# On paper
Suppose $r^n \to L$, and let $\delta = |r| - 1 > 0$. Taking $\varepsilon = 1$, there is $N$ with $|r^n - L| < 1$ for $n \ge N$, hence $|r^n| < |L| + 1$ for $n \ge N$. By Bernoulli's inequality, $|r^n| = (1 + \delta)^n \ge 1 + n\delta$ for all $n$. Choose $m$ with $m\delta > |L| + 1$ and let $n = m + N$. Then $|r^n| \ge 1 + n\delta > m\delta > |L| + 1$, contradicting $n \ge N$. So $(r^n)$ diverges.
-/
