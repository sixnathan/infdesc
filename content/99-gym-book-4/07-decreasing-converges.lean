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
id: gym-book-4.decreasing-converges
title: "Monotone convergence, decreasing version"
difficulty: 2
tags: sequences completeness
needs: series inequalities
goal_form: intro hdec hm
---

# Intro

$x_n \to L$ is `ConvergesTo x L`: for every $\varepsilon > 0$ there is $N$ with $|x_n - L| < \varepsilon$ for all $n \ge N$. `monotone_convergence` from the Series world is available.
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

/-- A decreasing sequence of reals that is bounded below converges. (Book, Exercise 9.2.49) -/
theorem book4_decreasing_converges (x : ℕ → ℝ) (m : ℝ) :
    (∀ n, x (n + 1) ≤ x n) → (∀ n, m ≤ x n) → ∃ L, ConvergesTo x L := by
  hint (hidden := true) "Try `intro hdec hm`."
  intro hdec hm
  hint (hidden := true) "Turn the sequence upside down: $-x_n$ increases and is bounded above by $-m$."
  hint (hidden := true) "If $-x_n \\to L$, then $x_n \\to -L$, since $|x_n - (-L)| = |-x_n - L|$."
  hint (hidden := true) "Try `have hinc : ∀ n, -x n ≤ -x (n + 1)`, then `have hbdd : ∀ n, -x n ≤ -m`, then `obtain ⟨L, hL⟩ := monotone_convergence (fun n => -x n) (-m) hinc hbdd`."
  have hinc : ∀ n, -x n ≤ -x (n + 1) := by
    intro n
    have := hdec n
    linarith
  have hbdd : ∀ n, -x n ≤ -m := by
    intro n
    have := hm n
    linarith
  obtain ⟨L, hL⟩ := monotone_convergence (fun n => -x n) (-m) hinc hbdd
  use -L
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  use N
  intro n hn
  have h : |-x n - L| < ε := hN n hn
  rw [abs_lt] at h ⊢
  constructor
  · linarith
  · linarith

/-!
# On paper
Let $y_n = -x_n$. Since $x_{n+1} \le x_n$, we have $y_n \le y_{n+1}$, and since $m \le x_n$, we have $y_n \le -m$. So $(y_n)$ is increasing and bounded above, and by the monotone convergence theorem $y_n \to L$ for some $L$. Then $x_n \to -L$: given $\varepsilon > 0$, choose $N$ with $|y_n - L| < \varepsilon$ for $n \ge N$; then $|x_n - (-L)| = |-(y_n - L)| = |y_n - L| < \varepsilon$.
-/
