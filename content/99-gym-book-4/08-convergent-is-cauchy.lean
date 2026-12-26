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
id: gym-book-4.convergent-is-cauchy
title: "Convergent sequences are Cauchy"
difficulty: 2
tags: sequences convergence
needs: convergence inequalities
goal_form: intro h
---

# Intro

$x_n \to L$ is `ConvergesTo x L`: for every $\varepsilon > 0$ there is $N$ with $|x_n - L| < \varepsilon$ for all $n \ge N$.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $x_n \to L$, then $(x_n)$ is a Cauchy sequence: for every $\varepsilon > 0$ there is $N$ with $|x_m - x_n| < \varepsilon$ for all $m, n \ge N$. (Book, Exercise 9.2.61) -/
theorem book4_convergent_is_cauchy (x : ℕ → ℝ) (L : ℝ) :
    ConvergesTo x L → ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| < ε := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Use $\\varepsilon/2$ and go through $L$: $|x_m - x_n| \\le |x_m - L| + |L - x_n|$."
  hint (hidden := true) "`abs_sub_le a b c : |a - c| ≤ |a - b| + |b - c|` and `abs_sub_comm`."
  hint (hidden := true) "Try `intro ε hε` then `obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)`."
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := hN m hm
  have h2 := hN n hn
  have := abs_sub_le (x m) L (x n)
  rw [abs_sub_comm L (x n)] at this
  linarith

/-!
# On paper
Let $\varepsilon > 0$. Since $x_n \to L$ there is $N$ with $|x_n - L| < \varepsilon/2$ for all $n \ge N$. For $m, n \ge N$, the triangle inequality gives
$$|x_m - x_n| \le |x_m - L| + |L - x_n| < \tfrac{\varepsilon}{2} + \tfrac{\varepsilon}{2} = \varepsilon.$$
So $(x_n)$ is Cauchy.
-/
