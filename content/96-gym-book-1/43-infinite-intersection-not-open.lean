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
id: gym-book-1.infinite-intersection-not-open
title: "An infinite intersection of open sets"
difficulty: 3
tags: sets indexed-families open-sets archimedean
needs: finite-sets
---

# Intro

`IsOpenR U`: every $a \in U$ has some $\delta > 0$ with $(a - \delta, a + \delta) \subseteq U$. `Set.Ioo a b` is $(a, b)$. Use `exists_nat_one_div_lt`.
-/

/-- `U ⊆ ℝ` is open: every point of `U` has an interval `(a - δ, a + δ)` around it inside `U`. -/
def IsOpenR (U : Set ℝ) : Prop := ∀ a ∈ U, ∃ δ > 0, Set.Ioo (a - δ) (a + δ) ⊆ U

/-- $\left(0, 1 + \frac1n\right)$ is open for every $n \ge 1$, but $\bigcap_{n \ge 1} \left(0, 1 + \frac1n\right)$ is not open. (Book, Exercise 2.E.18(b)) -/
theorem book1_infinite_intersection_not_open : (∀ n : ℕ, 1 ≤ n → IsOpenR (Set.Ioo 0 (1 + 1 / n))) ∧
    ¬ IsOpenR (⋂ n : ℕ, ⋂ (_ : 1 ≤ n), Set.Ioo (0 : ℝ) (1 + 1 / n)) := by
  hint (hidden := true) "The intersection is $(0, 1]$. It contains $1$, but for any $\\delta > 0$, $1 + \\frac{1}{m+1}$ is within $\\delta$ of $1$ (for suitable $m$) and not in $(0, 1 + \\frac{1}{m+1})$."
  hint (hidden := true) "Show `(1 : ℝ) ∈ ⋂ …` with `simp only [Set.mem_iInter]`; then get $m$ from `exists_nat_one_div_lt hδ` and use the index $m + 1$."
  hint (hidden := true) "Try `constructor`, then `rintro n - a ⟨h0, h1⟩`."
  constructor
  · rintro n - a ⟨h0, h1⟩
    refine ⟨min a (1 + 1 / n - a), lt_min h0 (by linarith), ?_⟩
    rintro x ⟨hx1, hx2⟩
    have := min_le_left a (1 + 1 / n - a)
    have := min_le_right a (1 + 1 / n - a)
    exact ⟨by linarith, by linarith⟩
  · intro h
    have h1 : (1 : ℝ) ∈ ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), Set.Ioo (0 : ℝ) (1 + 1 / n) := by
      simp only [Set.mem_iInter]
      intro n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : (0 : ℝ) < 1 / n := div_pos one_pos (by linarith)
      exact ⟨by norm_num, by linarith⟩
    obtain ⟨δ, hδ, hs⟩ := h 1 h1
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hin := hs (show 1 + 1 / ((m : ℝ) + 1) ∈ Set.Ioo (1 - δ) (1 + δ) from
      ⟨by linarith, by linarith⟩)
    simp only [Set.mem_iInter] at hin
    have h2 := (hin (m + 1) (by omega)).2
    push_cast at h2
    linarith

/-!
# On paper
Each $(0, 1 + \frac1n)$ is open: for $a$ in it, $\delta = \min(a, 1 + \frac1n - a)$ works as for $(0, 1)$.

The intersection $I$ contains $1$, since $0 < 1 < 1 + \frac1n$ for all $n \ge 1$. Suppose $I$ were open: then $(1 - \delta, 1 + \delta) \subseteq I$ for some $\delta > 0$. Choose $m$ with $\frac{1}{m+1} < \delta$. Then $x = 1 + \frac{1}{m+1}$ lies within $\delta$ of $1$, so $x \in I$, and in particular $x < 1 + \frac{1}{m+1}$ (taking $n = m + 1$), which is false. So $I$ is not open.
-/
