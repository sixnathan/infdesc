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
id: gym-book-4.square-of-limit
title: "Squaring preserves limits"
difficulty: 3
tags: sequences convergence
needs: convergence inequalities
goal_form: intro h
---

# Intro

$x_n \to L$ is `ConvergesTo x L`: for every $\varepsilon > 0$ there is $N$ with $|x_n - L| < \varepsilon$ for all $n \ge N$. The book asks whether this always holds; it does.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $x_n \to a$, then $x_n^2 \to a^2$. (Book, Exercise 9.E.24) -/
theorem book4_square_of_limit (x : ℕ → ℝ) (a : ℝ) :
    ConvergesTo x a → ConvergesTo (fun n => x n ^ 2) (a ^ 2) := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "$|x_n^2 - a^2| = |x_n - a|\\,|x_n + a|$. Eventually $|x_n - a| < 1$, which bounds $|x_n + a| \\le 2|a| + 1$; make $|x_n - a| < \\varepsilon / (2|a| + 1)$ too."
  hint (hidden := true) "Get two indices from `h 1 one_pos` and `h (ε / (2 * |a| + 1)) (by positivity)`, take their `max`, and finish with a `calc` using `abs_mul` and `gcongr`."
  hint (hidden := true) "Try `intro ε hε` then `have hpos : 0 < 2 * |a| + 1 := by positivity`."
  intro ε hε
  have hpos : 0 < 2 * |a| + 1 := by positivity
  obtain ⟨N₁, h1⟩ := h 1 one_pos
  obtain ⟨N₂, h2⟩ := h (ε / (2 * |a| + 1)) (by positivity)
  use max N₁ N₂
  intro n hn
  rw [ge_iff_le, max_le_iff] at hn
  have e1 := h1 n hn.1
  have e2 := h2 n hn.2
  have hsum : |x n + a| ≤ 2 * |a| + 1 := by
    rw [abs_lt] at e1
    rw [abs_le]
    constructor <;> linarith [le_abs_self a, neg_abs_le a]
  have hfac : x n ^ 2 - a ^ 2 = (x n - a) * (x n + a) := by ring
  calc |x n ^ 2 - a ^ 2| = |x n - a| * |x n + a| := by rw [hfac, abs_mul]
    _ ≤ |x n - a| * (2 * |a| + 1) := by gcongr
    _ < ε / (2 * |a| + 1) * (2 * |a| + 1) := by gcongr
    _ = ε := by field_simp

/-!
# On paper
Let $\varepsilon > 0$ and $C = 2|a| + 1 > 0$. Choose $N_1$ with $|x_n - a| < 1$ for $n \ge N_1$, and $N_2$ with $|x_n - a| < \varepsilon / C$ for $n \ge N_2$. For $n \ge \max(N_1, N_2)$ we have $|x_n + a| \le |x_n - a| + 2|a| < C$, so
$$|x_n^2 - a^2| = |x_n - a|\,|x_n + a| \le |x_n - a| \cdot C < \frac{\varepsilon}{C} \cdot C = \varepsilon.$$
Hence $x_n^2 \to a^2$.
-/
