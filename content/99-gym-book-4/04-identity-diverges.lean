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
id: gym-book-4.identity-diverges
title: "The sequence 0, 1, 2, 3, … diverges"
difficulty: 2
tags: sequences convergence
needs: convergence inequalities
---

# Intro

$x_n \to L$ is `ConvergesTo x L`: for every $\varepsilon > 0$ there is $N$ with $|x_n - L| < \varepsilon$ for all $n \ge N$.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- The sequence $y_n = n$ does not converge to any real number. (Book, Exercise 9.2.23) -/
theorem book4_identity_diverges : ¬ ∃ L, ConvergesTo (fun n => (n : ℝ)) L := by
  hint (hidden := true) "Take $\\varepsilon = 1$. Eventually $n < L + 1$, but some large $n$ beats $L + 1$."
  hint (hidden := true) "`exists_nat_gt (L + 1)` gives $m > L + 1$; test the index $m + N$, and use `abs_lt`."
  hint (hidden := true) "Try `rintro ⟨L, h⟩` then `obtain ⟨N, hN⟩ := h 1 one_pos`."
  rintro ⟨L, h⟩
  obtain ⟨N, hN⟩ := h 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (L + 1)
  have := hN (m + N) (by omega)
  rw [abs_lt] at this
  push_cast at this
  have : (0 : ℝ) ≤ N := by positivity
  linarith

/-!
# On paper
Suppose $y_n \to L$. With $\varepsilon = 1$ there is $N$ such that $|n - L| < 1$, so $n < L + 1$, for all $n \ge N$. By the Archimedean property choose a natural number $m > L + 1$. Then $n = m + N \ge N$, yet $n \ge m > L + 1$, a contradiction. So $(y_n)$ diverges.
-/
