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
difficulty: 3
tags: sequences completeness
---

# Intro

$x_n \to L$ is `ConvergesTo x L`: for every $\varepsilon > 0$ there is $N$ with $|x_n - L| < \varepsilon$ for all $n \ge N$. The limit comes from completeness: `⨅ n, x n` is the infimum of the terms.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- A decreasing sequence of reals that is bounded below converges. (Book, Exercise 9.2.49) -/
theorem book4_decreasing_converges (x : ℕ → ℝ) (m : ℝ) (hdec : ∀ n, x (n + 1) ≤ x n)
    (hm : ∀ n, m ≤ x n) : ∃ L, ConvergesTo x L := by
  hint (hidden := true) "The limit is the infimum $L$ of the terms. Since $L + \\varepsilon$ is not a lower bound, some $x_N < L + \\varepsilon$, and every later term lies between $L$ and $x_N$."
  hint (hidden := true) "`BddBelow (Set.range x)`; `ciInf_le` (the infimum is below each term), `exists_lt_of_ciInf_lt`, and `antitone_nat_of_succ_le hdec : m ≤ n → x n ≤ x m`."
  hint (hidden := true) "Try `have hbdd : BddBelow (Set.range x) := ⟨m, by rintro _ ⟨n, rfl⟩; exact hm n⟩`."
  have hbdd : BddBelow (Set.range x) := ⟨m, by rintro _ ⟨n, rfl⟩; exact hm n⟩
  refine ⟨⨅ n, x n, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt (show ⨅ n, x n < (⨅ n, x n) + ε by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : x n ≤ x N := antitone_nat_of_succ_le hdec hn
  have h2 : ⨅ n, x n ≤ x n := ciInf_le hbdd n
  rw [abs_lt]
  constructor <;> linarith

/-!
# On paper
The set $\{x_n\}$ is inhabited and bounded below by $m$, so by completeness it has an infimum $L$. Let $\varepsilon > 0$. Since $L + \varepsilon > L$, it is not a lower bound, so $x_N < L + \varepsilon$ for some $N$. For $n \ge N$, the sequence is decreasing, so $x_n \le x_N < L + \varepsilon$, and $L \le x_n$ since $L$ is a lower bound. Hence $|x_n - L| < \varepsilon$ for all $n \ge N$, so $x_n \to L$.
-/
