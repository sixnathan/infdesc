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
id: gym-book-1.open-iff-intervals
title: "Open sets with arbitrary intervals"
difficulty: 2
tags: sets open-sets
needs: sets numbers
---

# Intro

`IsOpenR U`: every $a \in U$ has some $\delta > 0$ with $(a - \delta, a + \delta) \subseteq U$. `Set.Ioo a b` is $(a, b)$.
-/

/-- `U ⊆ ℝ` is open: every point of `U` has an interval `(a - δ, a + δ)` around it inside `U`. -/
def IsOpenR (U : Set ℝ) : Prop := ∀ a ∈ U, ∃ δ > 0, Set.Ioo (a - δ) (a + δ) ⊆ U

/-- $U \subseteq \mathbb{R}$ is open if and only if for all $a \in U$ there exist $u, v \in \mathbb{R}$ with $u < a < v$ and $(u, v) \subseteq U$. (Book, Exercise 2.E.17) -/
theorem book1_open_iff_intervals (U : Set ℝ) :
    IsOpenR U ↔ ∀ a ∈ U, ∃ u v : ℝ, u < a ∧ a < v ∧ Set.Ioo u v ⊆ U := by
  hint (hidden := true) "($\\Rightarrow$) Take $u = a - \\delta$, $v = a + \\delta$. ($\\Leftarrow$) Take $\\delta = \\min(a - u, v - a)$."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h a ha
    obtain ⟨δ, hδ, hs⟩ := h a ha
    exact ⟨a - δ, a + δ, by linarith, by linarith, hs⟩
  · intro h a ha
    obtain ⟨u, v, hu, hv, hs⟩ := h a ha
    refine ⟨min (a - u) (v - a), lt_min (by linarith) (by linarith), ?_⟩
    rintro x ⟨h1, h2⟩
    have := min_le_left (a - u) (v - a)
    have := min_le_right (a - u) (v - a)
    exact hs ⟨by linarith, by linarith⟩

/-!
# On paper
($\Rightarrow$) If $(a - \delta, a + \delta) \subseteq U$ with $\delta > 0$, take $u = a - \delta < a < a + \delta = v$.

($\Leftarrow$) Given $u < a < v$ with $(u, v) \subseteq U$, let $\delta = \min(a - u, v - a) > 0$. If $|x - a| < \delta$, then $x > a - (a - u) = u$ and $x < a + (v - a) = v$, so $(a - \delta, a + \delta) \subseteq (u, v) \subseteq U$.
-/
