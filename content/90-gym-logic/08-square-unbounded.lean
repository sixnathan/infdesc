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
id: gym-logic.square-unbounded
title: No upper bound for squares
difficulty: 2
tags: quantifiers negation reals
needs: numbers
---
-/

/-- There is no real $M$ with $x^2 \le M$ for every real $x$. -/
theorem gym_square_unbounded : ¬ ∃ M : ℝ, ∀ x : ℝ, x ^ 2 ≤ M := by
  hint (hidden := true) "Given $M$, choose an $x$ whose square beats it. $x = |M| + 1$ works: $x^2 \\ge x > |M| \\ge M$."
  hint (hidden := true) "Try `rintro ⟨M, hM⟩`."
  rintro ⟨M, hM⟩
  have h := hM (|M| + 1)
  have h1 : M ≤ |M| := le_abs_self M
  have h2 : 0 ≤ |M| := abs_nonneg M
  nlinarith

/-!
# On paper
Suppose $M$ were such a bound. Let $x = |M| + 1$. Then $x \ge 1$, so
$x^2 \ge x = |M| + 1 > |M| \ge M$, contradicting $x^2 \le M$. So no such $M$ exists.

The negation of "$\exists M\ \forall x,\ x^2 \le M$" is "$\forall M\ \exists x,\ x^2 > M$": the
proof supplies that $x$ for an arbitrary $M$.
-/
