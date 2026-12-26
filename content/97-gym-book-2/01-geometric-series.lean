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
id: gym-book-2.geometric-series
title: The geometric series
difficulty: 2
tags: induction sums
needs: induction series
goal_form: intro hr n
---
-/

/-- Let $a, r \in \mathbb{R}$ with $r \ne 1$. Then $\sum_{k=0}^{n} a r^k = \dfrac{a(1 - r^{n+1})}{1 - r}$ for all $n \in \mathbb{N}$. (Book, Exercise 4.2.11) -/
theorem gym_book2_geometric_series (a r : ℝ) :
    r ≠ 1 → ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), a * r ^ k = a * (1 - r ^ (n + 1)) / (1 - r)) := by
  hint (hidden := true) "Try `intro hr n`."
  intro hr n
  hint (hidden := true) "Clear the denominator first ($1 - r \\ne 0$), then induct on $n$."
  hint (hidden := true) "`eq_div_iff` turns `x = y / z` into `x * z = y` given `z ≠ 0`; in the step, `Finset.sum_range_succ` splits off the last term."
  hint (hidden := true) "Try `have h : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)`."
  have h : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [eq_div_iff h]
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

/-!
# On paper
Since $r \ne 1$, it suffices to prove $(1 - r)\sum_{k=0}^{n} a r^k = a(1 - r^{n+1})$, by induction on $n$. For $n = 0$ both sides are $a(1 - r)$. Suppose it holds for $n$. Then
$$(1-r)\sum_{k=0}^{n+1} a r^k = a(1 - r^{n+1}) + (1 - r) a r^{n+1} = a - a r^{n+2} = a(1 - r^{n+2}),$$
which is the statement for $n + 1$. Dividing by $1 - r$ gives the formula.
-/
