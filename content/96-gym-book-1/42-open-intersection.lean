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
id: gym-book-1.open-intersection
title: "Intersections of open sets"
difficulty: 2
tags: sets open-sets
needs: set-operations numbers
goal_form: intro hU hV
---

# Intro

`IsOpenR U`: every $a \in U$ has some $\delta > 0$ with $(a - \delta, a + \delta) \subseteq U$. `Set.Ioo a b` is $(a, b)$. We do the case of two sets; induction on $n$ gives finitely many.
-/

/-- `U ⊆ ℝ` is open: every point of `U` has an interval `(a - δ, a + δ)` around it inside `U`. -/
def IsOpenR (U : Set ℝ) : Prop := ∀ a ∈ U, ∃ δ > 0, Set.Ioo (a - δ) (a + δ) ⊆ U

/-- If $U$ and $V$ are open subsets of $\mathbb{R}$, then $U \cap V$ is open. (Book, Exercise 2.E.18(a), for two sets) -/
theorem book1_open_intersection (U V : Set ℝ) :
    IsOpenR U → IsOpenR V → IsOpenR (U ∩ V) := by
  hint (hidden := true) "Try `intro hU hV`."
  intro hU hV
  hint (hidden := true) "Each of $U$, $V$ gives a radius around $a$; the smaller one works for both."
  hint (hidden := true) "Try `rintro a ⟨haU, haV⟩`."
  rintro a ⟨haU, haV⟩
  obtain ⟨δ, hδ, hs⟩ := hU a haU
  obtain ⟨ε, hε, ht⟩ := hV a haV
  refine ⟨min δ ε, lt_min hδ hε, ?_⟩
  rintro x ⟨h1, h2⟩
  have := min_le_left δ ε
  have := min_le_right δ ε
  exact ⟨hs ⟨by linarith, by linarith⟩, ht ⟨by linarith, by linarith⟩⟩

/-!
# On paper
Let $a \in U \cap V$. Since $U$ is open there is $\delta > 0$ with $(a - \delta, a + \delta) \subseteq U$; since $V$ is open there is $\varepsilon > 0$ with $(a - \varepsilon, a + \varepsilon) \subseteq V$. Let $r = \min(\delta, \varepsilon) > 0$. Then $(a - r, a + r)$ is contained in both intervals, hence in $U \cap V$. By induction the intersection of any finite number of open sets is open.
-/
