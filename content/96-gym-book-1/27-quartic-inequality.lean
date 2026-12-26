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
id: gym-book-1.quartic-inequality
title: "A quartic inequality as intervals"
difficulty: 3
tags: inequalities sets intervals
needs: set-operations numbers
---
-/

/-- $\{x \in \mathbb{R} \mid x^4 - 5x^2 + 4 > 0\} = (-\infty, -2) \cup (-1, 1) \cup (2, \infty)$. (Book, Exercise 2.2.31) -/
theorem book1_quartic_inequality : {x : ℝ | x ^ 4 - 5 * x ^ 2 + 4 > 0} = Set.Iio (-2) ∪ Set.Ioo (-1) 1 ∪ Set.Ioi 2 := by
  hint (hidden := true) "Factor: $x^4 - 5x^2 + 4 = (x^2 - 1)(x^2 - 4)$. It is positive exactly when both factors have the same strict sign."
  hint (hidden := true) "For $\\subseteq$, argue by contradiction: outside the three intervals, $1 ≤ x^2 ≤ 4$, so the product is $≤ 0$ (`mul_nonpos_of_nonneg_of_nonpos`). For $\\supseteq$, use `positivity` or `mul_pos_of_neg_of_neg`."
  hint (hidden := true) "Try `ext x`, then `simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioo, Set.mem_Ioi]`."
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioo, Set.mem_Ioi]
  have hf : x ^ 4 - 5 * x ^ 2 + 4 = (x ^ 2 - 1) * (x ^ 2 - 4) := by ring
  rw [hf]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    by_cases hx : x ≤ -1
    · have p1 : 0 ≤ x ^ 2 - 1 := by nlinarith
      have p2 : x ^ 2 - 4 ≤ 0 := by nlinarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos p1 p2]
    · have hx1 : 1 ≤ x := h2 (by linarith)
      have p1 : 0 ≤ x ^ 2 - 1 := by nlinarith
      have p2 : x ^ 2 - 4 ≤ 0 := by nlinarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos p1 p2]
  · rintro ((h | ⟨h1, h2⟩) | h)
    · have p1 : 0 < x ^ 2 - 1 := by nlinarith
      have p2 : 0 < x ^ 2 - 4 := by nlinarith
      positivity
    · have p1 : x ^ 2 - 1 < 0 := by nlinarith
      have p2 : x ^ 2 - 4 < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg p1 p2
    · have p1 : 0 < x ^ 2 - 1 := by nlinarith
      have p2 : 0 < x ^ 2 - 4 := by nlinarith
      positivity

/-!
# On paper
Write $f(x) = x^4 - 5x^2 + 4 = (x^2 - 1)(x^2 - 4)$.

($\supseteq$) If $x < -2$ or $x > 2$, then $x^2 > 4$, so both factors are positive. If $-1 < x < 1$, then $x^2 < 1$, so both factors are negative. In each case $f(x) > 0$.

($\subseteq$) Suppose $x$ is in none of the intervals: $-2 \le x \le 2$ and $x \notin (-1, 1)$, so $x \le -1$ or $x \ge 1$. Then $1 \le x^2 \le 4$, so $x^2 - 1 \ge 0 \ge x^2 - 4$ and $f(x) \le 0$.
-/
