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
id: gym-book-4.eventually-nonzero
title: "A nonzero limit keeps the terms nonzero"
difficulty: 2
tags: sequences convergence
needs: convergence inequalities
---

# Intro

$x_n \to L$ is `ConvergesTo x L`: for every $\varepsilon > 0$ there is $N$ with $|x_n - L| < \varepsilon$ for all $n \ge N$.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $x_n \to L$ with $L \ne 0$, then $x_n \ne 0$ for all large enough $n$. On the other hand, some sequence converges to $0$ without being eventually nonzero. (Book, Exercise 9.2.28) -/
theorem book4_eventually_nonzero :
    (∀ (x : ℕ → ℝ) (L : ℝ), ConvergesTo x L → L ≠ 0 → ∃ N, ∀ n ≥ N, x n ≠ 0) ∧
    ∃ x : ℕ → ℝ, ConvergesTo x 0 ∧ ¬ ∃ N, ∀ n ≥ N, x n ≠ 0 := by
  hint (hidden := true) "Use $\\varepsilon = |L|$: a zero term would give $|0 - L| < |L|$. For the second part, the zero sequence will do."
  hint (hidden := true) "`abs_pos.mpr hL : 0 < |L|`; after substituting $x_n = 0$, `zero_sub` and `abs_neg` simplify."
  hint (hidden := true) "Try `constructor`, then `intro x L h hL` and `obtain ⟨N, hN⟩ := h |L| (abs_pos.mpr hL)`."
  constructor
  · intro x L h hL
    obtain ⟨N, hN⟩ := h |L| (abs_pos.mpr hL)
    use N
    intro n hn hx
    have := hN n hn
    rw [hx, zero_sub, abs_neg] at this
    linarith
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro ε hε
      use 0
      intro n _
      dsimp only
      rw [sub_self, abs_zero]
      exact hε
    · rintro ⟨N, hN⟩
      exact hN N le_rfl rfl

/-!
# On paper
Suppose $x_n \to L \ne 0$. Then $|L| > 0$, so there is $N$ with $|x_n - L| < |L|$ for all $n \ge N$. If $x_n = 0$ for some $n \ge N$, this reads $|L| < |L|$, which is absurd. Hence $x_n \ne 0$ for all $n \ge N$.

For the second claim take $x_n = 0$ for all $n$. It converges to $0$ (every term is at distance $0 < \varepsilon$ from $0$), but for every $N$ the term $x_N$ is $0$, so it is not eventually nonzero.
-/
