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
id: gym-book-4.no-multiplicative-cancellation
title: "Cardinal multiplication does not cancel"
difficulty: 2
tags: cardinal-arithmetic
needs: cardinal-arithmetic
---
-/

open Cardinal

/-- It is not true that $\kappa \cdot \mu \le \nu \cdot \mu$ and $\mu > 0$ imply $\kappa \le \nu$ for all cardinals $\kappa, \nu, \mu$. (Book, Exercise 10.E.28(b)) -/
theorem book4_no_multiplicative_cancellation :
    ¬ ∀ κ ν μ : Cardinal.{0}, 0 < μ → κ * μ ≤ ν * μ → κ ≤ ν := by
  hint (hidden := true) "Take $\\mu = \\aleph_0$: two copies of $\\mathbb{N}$ are still countable, so $2 \\cdot \\aleph_0 = \\aleph_0 = 1 \\cdot \\aleph_0$, but $2 \\not\\le 1$."
  hint (hidden := true) "`aleph0_pos : 0 < ℵ₀`; `simp` simplifies $2 \\cdot \\aleph_0$, and `norm_num` refutes $2 \\le 1$."
  hint (hidden := true) "Try `intro h` then `have := h 2 1 ℵ₀ aleph0_pos (by simp)`."
  intro h
  have := h 2 1 ℵ₀ aleph0_pos (by simp)
  norm_num at this

/-!
# On paper
Take $\kappa = 2$, $\nu = 1$, $\mu = \aleph_0 > 0$. The set $\{0, 1\} \times \mathbb{N}$ is countably infinite (send $(i, n)$ to $2n + i$), so $2 \cdot \aleph_0 = \aleph_0 = 1 \cdot \aleph_0$, and in particular $\kappa\mu \le \nu\mu$. But $2 \le 1$ is false. So the implication fails.
-/
