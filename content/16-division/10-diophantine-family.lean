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
id: division.diophantine-family
title: One solution gives many
disabled_tactics: linarith nlinarith
goal_form: intro h
---

# Intro

**Definition.** A *linear Diophantine equation* asks for integer solutions of
`a * x + b * y = c`. One solution `(x₀, y₀)` gives infinitely many.

Type `\l` for ←.

> The book also shows that, after dividing by the gcd, every solution has this form.
-/

/-- If $ax_0 + by_0 = c$ then $a(x_0 + bt) + b(y_0 - at) = c$ for every integer $t$. -/
theorem division_diophantine_family (a b c x₀ y₀ : ℤ) :
    a * x₀ + b * y₀ = c → ∀ t : ℤ, a * (x₀ + b * t) + b * (y₀ - a * t) = c := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "The goal starts with `∀ t`."
  hint (hidden := true) "Try `intro t`."
  intro t
  hint "How does the left side differ from `a * x₀ + b * y₀`?"
  hint (hidden := true) "It changes by `a * b * t - b * a * t = 0`."
  hint (hidden := true) "Try `rw [← h]`, then `ring`."
  rw [← h]
  ring

/-!
# On paper

Let $t$ be an integer. Expanding,
$$a(x_0 + bt) + b(y_0 - at) = ax_0 + by_0 + abt - abt = ax_0 + by_0 = c.$$
So $(x_0 + bt, y_0 - at)$ is a solution for every $t$.
-/
