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
id: gym-book-4.no-additive-cancellation
title: "Cardinal addition does not cancel"
difficulty: 2
tags: cardinal-arithmetic
needs: cardinal-arithmetic
---
-/

open Cardinal

/-- It is not true that $\kappa + \mu \le \nu + \mu$ implies $\kappa \le \nu$ for all cardinals $\kappa, \nu, \mu$. (Book, Exercise 10.E.27(b)) -/
theorem book4_no_additive_cancellation : ¬ ∀ κ ν μ : Cardinal.{0}, κ + μ ≤ ν + μ → κ ≤ ν := by
  hint (hidden := true) "Let $\\mu = \\aleph_0$ absorb the difference: $1 + \\aleph_0 = \\aleph_0 = 0 + \\aleph_0$, but $1 \\not\\le 0$."
  hint (hidden := true) "`simp` knows $1 + \\aleph_0 = \\aleph_0$ and $1 \\le 0$ is false."
  hint (hidden := true) "Try `intro h` then `have := h 1 0 ℵ₀ (by simp)`."
  intro h
  have := h 1 0 ℵ₀ (by simp)
  simp at this

/-!
# On paper
Take $\kappa = 1$, $\nu = 0$ and $\mu = \aleph_0$. Adding one element to a countably infinite set leaves it countably infinite, so $1 + \aleph_0 = \aleph_0 = 0 + \aleph_0$; in particular $\kappa + \mu \le \nu + \mu$. But $1 \le 0$ is false, since there is no function from a one-element set to the empty set. So the implication fails.
-/
