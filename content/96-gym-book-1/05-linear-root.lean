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
id: gym-book-1.linear-root
title: "Linear polynomials have rational roots"
difficulty: 1
tags: logic existence rationals
needs: inequalities
goal_form: intro ha
---
-/

/-- Every linear polynomial $ax + b$ over $\mathbb{Q}$ (so $a \neq 0$) has a rational root. (Book, Exercise 1.2.14) -/
theorem book1_linear_root (a b : ℚ) :
    a ≠ 0 → ∃ x : ℚ, a * x + b = 0 := by
  hint (hidden := true) "Try `intro ha`."
  intro ha
  hint (hidden := true) "Solve $ax + b = 0$ for $x$ and check your answer."
  hint (hidden := true) "After `use`, `field_simp` clears the division by $a$."
  hint (hidden := true) "Try `use -b / a`."
  use -b / a
  field_simp
  ring

/-!
# On paper
Let $a, b \in \mathbb{Q}$ with $a \ne 0$, and let $x = -\frac ba$. Since $\mathbb{Q}$ is closed under division by nonzero numbers and under negation, $x \in \mathbb{Q}$. And
$$ax + b = a \cdot \left(-\frac ba\right) + b = -b + b = 0,$$
so $x$ is a rational root of $ax + b$. This proves the existential statement by exhibiting a witness.
-/
