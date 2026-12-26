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
id: gym-book-1.open-intervals
title: "Open and half-open intervals"
difficulty: 2
tags: sets open-sets intervals
needs: sets numbers
---

# Intro

`IsOpenR U`: every $a \in U$ has some $\delta > 0$ with $(a - \delta, a + \delta) \subseteq U$. `Set.Ioo a b` is $(a, b)$. `Set.Ioc a b` is $(a, b]$.
-/

/-- `U ⊆ ℝ` is open: every point of `U` has an interval `(a - δ, a + δ)` around it inside `U`. -/
def IsOpenR (U : Set ℝ) : Prop := ∀ a ∈ U, ∃ δ > 0, Set.Ioo (a - δ) (a + δ) ⊆ U

/-- $(0, 1)$ is open, and $(0, 1]$ is not open. (Book, Exercise 2.E.16(b)(c)) -/
theorem book1_open_intervals : IsOpenR (Set.Ioo 0 1) ∧ ¬ IsOpenR (Set.Ioc 0 1) := by
  hint (hidden := true) "For $a \\in (0, 1)$, take $\\delta = \\min(a, 1 - a)$. For $(0, 1]$, the point $1$ fails: $1 + \\frac\\delta2$ is close to $1$ but outside."
  hint (hidden := true) "`lt_min`, `min_le_left` and `min_le_right` give `linarith` what it needs."
  hint (hidden := true) "Try `constructor`, then `rintro a ⟨h0, h1⟩`."
  constructor
  · rintro a ⟨h0, h1⟩
    refine ⟨min a (1 - a), lt_min h0 (by linarith), ?_⟩
    rintro x ⟨hx1, hx2⟩
    have := min_le_left a (1 - a)
    have := min_le_right a (1 - a)
    exact ⟨by linarith, by linarith⟩
  · intro h
    obtain ⟨δ, hδ, hs⟩ := h 1 ⟨by norm_num, le_refl 1⟩
    have hm := hs (show 1 + δ / 2 ∈ Set.Ioo (1 - δ) (1 + δ) from ⟨by linarith, by linarith⟩)
    linarith [hm.2]

/-!
# On paper
$(0, 1)$ is open: given $0 < a < 1$, let $\delta = \min(a, 1 - a) > 0$. If $a - \delta < x < a + \delta$, then $x > a - a = 0$ and $x < a + (1 - a) = 1$, so $x \in (0, 1)$.

$(0, 1]$ is not open: suppose $\delta > 0$ and $(1 - \delta, 1 + \delta) \subseteq (0, 1]$. Then $1 + \frac\delta2$ is in the interval around $1$, so $1 + \frac\delta2 \le 1$, contradicting $\delta > 0$.
-/
