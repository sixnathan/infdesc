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
id: gym-book-1.integers-not-open
title: "The integers are not open"
difficulty: 2
tags: sets open-sets integers
needs: finite-sets
---

# Intro

`IsOpenR U`: every $a \in U$ has some $\delta > 0$ with $(a - \delta, a + \delta) \subseteq U$. `Set.Ioo a b` is $(a, b)$. The integers in $\mathbb{R}$ are `Set.range (fun n : ℤ ↦ (n : ℝ))`.
-/

/-- `U ⊆ ℝ` is open: every point of `U` has an interval `(a - δ, a + δ)` around it inside `U`. -/
def IsOpenR (U : Set ℝ) : Prop := ∀ a ∈ U, ∃ δ > 0, Set.Ioo (a - δ) (a + δ) ⊆ U

/-- $\mathbb{Z}$ is not an open subset of $\mathbb{R}$. (Book, Exercise 2.E.16(d)) -/
theorem book1_integers_not_open : ¬ IsOpenR (Set.range (fun n : ℤ ↦ (n : ℝ))) := by
  hint (hidden := true) "Around $0$, every interval $(-\\delta, \\delta)$ contains a point strictly between $0$ and $1$, which is not an integer. Use $\\frac{\\min(\\delta, 1)}{2}$."
  hint (hidden := true) "If $(n : ℝ)$ lies strictly between $0$ and $1$, `norm_cast` brings that to $\\mathbb{Z}$ and `omega` finishes."
  hint (hidden := true) "Try `intro h`, then `obtain ⟨δ, hδ, hs⟩ := h 0 ⟨0, by norm_num⟩`."
  intro h
  obtain ⟨δ, hδ, hs⟩ := h 0 ⟨0, by norm_num⟩
  have h1 := min_le_left δ 1
  have h2 := min_le_right δ 1
  have h3 : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨n, hn⟩ := hs (show min δ 1 / 2 ∈ Set.Ioo (0 - δ) (0 + δ) from ⟨by linarith, by linarith⟩)
  simp only at hn
  have hn0 : (0 : ℝ) < n := by rw [hn]; linarith
  have hn1 : (n : ℝ) < 1 := by rw [hn]; linarith
  norm_cast at hn0 hn1
  omega

/-!
# On paper
Suppose $\mathbb{Z}$ were open. Since $0 \in \mathbb{Z}$, there is $\delta > 0$ with $(-\delta, \delta) \subseteq \mathbb{Z}$. Let $t = \frac{\min(\delta, 1)}{2}$. Then $0 < t < \delta$, so $t \in (-\delta, \delta)$ and $t$ is an integer $n$. But also $t < 1$, so $0 < n < 1$, and no integer lies strictly between $0$ and $1$. Contradiction.
-/
