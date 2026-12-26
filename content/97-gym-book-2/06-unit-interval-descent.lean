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
id: gym-book-2.unit-interval-descent
title: The unit interval descends
difficulty: 1
tags: quantifiers
needs: numbers
---

# Intro

A set $X$ has *infinite descent* if for every $x \in X$ there is $y \in X$ with $y < x$.
-/

/-- The interval $(0, 1)$ has infinite descent. (Book, Exercise 4.3.18) -/
theorem gym_book2_unit_interval_descent :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ Set.Ioo (0 : ℝ) 1, y < x := by
  hint (hidden := true) "Halve $x$."
  hint (hidden := true) "Try `intro x hx` and then `obtain ⟨h0, h1⟩ := hx`."
  intro x hx
  obtain ⟨h0, h1⟩ := hx
  exact ⟨x / 2, ⟨by linarith, by linarith⟩, by linarith⟩

/-!
# On paper
Let $x \in (0, 1)$ and put $y = x/2$. Then $0 < y$ since $x > 0$, $y < x < 1$, and $y < x$ since $x > 0$. So $y \in (0,1)$ and $y < x$.
-/
