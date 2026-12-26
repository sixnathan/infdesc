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
id: gym-book-1.sum-difference-irrational
title: "Sum and difference"
difficulty: 2
tags: logic irrationality
needs: finite-sets
goal_form: intro hx
---

# Intro

`IsIrrational x` means `∀ q : ℚ, x ≠ q`: $x$ equals no rational number. `(q : ℝ)`, shown `↑q`, is `q` as a real; `push_cast` moves casts inwards.
-/

/-- A real number is irrational if it is not equal to any rational number. -/
def IsIrrational (x : ℝ) : Prop := ∀ q : ℚ, x ≠ q

/-- For all real numbers $x$ and $y$, if $x$ is irrational, then $x + y$ and $x - y$ are not both rational. (Book, Exercise 1.2.15) -/
theorem book1_sum_difference_irrational (x y : ℝ) :
    IsIrrational x → ¬ ((∃ q : ℚ, x + y = q) ∧ (∃ r : ℚ, x - y = r)) := by
  hint (hidden := true) "Try `intro hx`."
  intro hx
  hint (hidden := true) "If $x + y = q$ and $x - y = r$ with $q, r$ rational, then $x = \\frac{q + r}{2}$."
  hint (hidden := true) "After applying `hx`, `push_cast` and `linarith` finish."
  hint (hidden := true) "Try `rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩`."
  rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
  apply hx ((q + r) / 2)
  push_cast
  linarith

/-!
# On paper
Let $x$ be irrational and $y$ real, and suppose for contradiction that $x + y = q$ and $x - y = r$ with $q, r \in \mathbb{Q}$. Adding the equations gives $2x = q + r$, so
$$x = \frac{q + r}{2}.$$
But $\frac{q + r}{2}$ is rational, so $x$ is rational: a contradiction. Hence $x + y$ and $x - y$ are not both rational.
-/
