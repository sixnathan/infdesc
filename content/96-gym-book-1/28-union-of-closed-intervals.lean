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
id: gym-book-1.union-of-closed-intervals
title: "A union of closed intervals"
difficulty: 3
tags: sets indexed-families intervals archimedean
needs: finite-sets
---

# Intro

`exists_nat_one_div_lt : 0 < ε → ∃ n : ℕ, 1 / (n + 1) < ε` is the Archimedean property.
-/

/-- $\bigcup_{n \ge 1} \left[0, 1 - \frac1n\right] = [0, 1)$. (Book, Exercise 2.2.35) -/
theorem book1_union_of_closed_intervals : (⋃ n : ℕ, ⋃ (_ : 1 ≤ n), Set.Icc (0 : ℝ) (1 - 1 / n)) = Set.Ico 0 1 := by
  hint (hidden := true) "($\\subseteq$) $\\frac1n > 0$ for $n ≥ 1$. ($\\supseteq$) For $0 ≤ x < 1$, pick $n$ with $\\frac1n < 1 - x$."
  hint (hidden := true) "Use `exists_nat_one_div_lt` with $ε = 1 - x$ and take the index $n + 1$; `push_cast` then `linarith`."
  hint (hidden := true) "Try `ext x`, then `simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ico]`."
  ext x
  simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ico]
  constructor
  · rintro ⟨n, hn, h0, h1⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 1 / n := by
      apply div_pos one_pos
      linarith
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 1 - x by linarith)
    refine ⟨n + 1, by omega, h0, ?_⟩
    push_cast
    linarith

/-!
# On paper
($\subseteq$) If $0 \le x \le 1 - \frac1n$ with $n \ge 1$, then $\frac1n > 0$, so $x < 1$; hence $x \in [0, 1)$.

($\supseteq$) Let $0 \le x < 1$. Then $1 - x > 0$, and by the Archimedean property there is $n \ge 1$ with $\frac1n < 1 - x$, i.e. $x < 1 - \frac1n$. So $x \in [0, 1 - \frac1n]$ for this $n$, and $x$ lies in the union.
-/
