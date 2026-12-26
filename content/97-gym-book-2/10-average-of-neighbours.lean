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
id: gym-book-2.average-of-neighbours
title: Each term the average of its neighbours
difficulty: 2
tags: induction recurrences
needs: finite-sets
goal_form: intro h0 h1 h
---
-/

/-- Let $a, b \in \mathbb{R}$ and let $(x_n)$ satisfy $x_0 = a$, $x_1 = b$ and $x_n = \frac{x_{n-1} + x_{n+1}}{2}$ for all $n \ge 1$. Then $x_n = a + (b - a)n$ for all $n$. (Book, Exercise 4.E.13) -/
theorem gym_book2_average_of_neighbours (x : ℕ → ℝ) (a b : ℝ) :
    x 0 = a → x 1 = b → (∀ n ≥ 1, x n = (x (n - 1) + x (n + 1)) / 2) → ∀ n : ℕ, x n = a + (b - a) * n := by
  hint (hidden := true) "Try `intro h0 h1 h`."
  intro h0 h1 h
  hint (hidden := true) "The condition says $x_{n+1} = 2x_n - x_{n-1}$. Induct, carrying the formula for two consecutive terms."
  hint (hidden := true) "Prove `∀ n, x n = a + (b - a) * n ∧ x (n + 1) = a + (b - a) * (n + 1)` by induction; in the step use `h (k + 1)`."
  hint (hidden := true) "Try `have key : ∀ n : ℕ, x n = a + (b - a) * n ∧ x (n + 1) = a + (b - a) * (n + 1)`."
  have key : ∀ n : ℕ, x n = a + (b - a) * n ∧ x (n + 1) = a + (b - a) * (n + 1) := by
    intro n
    induction n with
    | zero => constructor <;> simp [h0, h1]
    | succ k ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have hk := h (k + 1) (by omega)
      rw [Nat.add_sub_cancel] at hk
      push_cast
      linarith [ih.1, ih.2]
  intro n
  exact (key n).1

/-!
# On paper
The hypothesis rearranges to $x_{n+1} = 2x_n - x_{n-1}$ for $n \ge 1$. We prove $x_n = a + (b-a)n$ by strong induction. It holds for $n = 0, 1$. If it holds for $n - 1$ and $n$ (with $n \ge 1$), then
$$x_{n+1} = 2(a + (b-a)n) - (a + (b-a)(n-1)) = a + (b-a)(n+1).$$
-/
