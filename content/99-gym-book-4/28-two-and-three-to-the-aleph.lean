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
id: gym-book-4.two-and-three-to-the-aleph
title: "Two and three to the power aleph-null"
difficulty: 3
tags: cardinal-arithmetic
needs: cardinal-arithmetic
---
-/

open Cardinal

/-- The statement "$2^\kappa < 3^\kappa$ for all cardinals $\kappa > 0$" is false. (Book, Exercise 10.E.46) -/
theorem book4_two_and_three_to_the_aleph :
    ¬ ∀ κ : Cardinal.{0}, 0 < κ → (2 : Cardinal) ^ κ < 3 ^ κ := by
  hint (hidden := true) "Take $\\kappa = \\aleph_0$. Since $3 \\le 2^{\\aleph_0}$, we get $3^{\\aleph_0} \\le (2^{\\aleph_0})^{\\aleph_0} = 2^{\\aleph_0 \\cdot \\aleph_0} = 2^{\\aleph_0}$."
  hint (hidden := true) "`power_le_power_right : a ≤ b → a ^ c ≤ b ^ c`, `power_mul`, `aleph0_mul_aleph0`; for $3 \\le 2^{\\aleph_0}$ combine `natCast_lt_aleph0` with `cantor ℵ₀`."
  hint (hidden := true) "Try `intro h` then `have := h ℵ₀ aleph0_pos`."
  intro h
  have := h ℵ₀ aleph0_pos
  have h3 : (3 : Cardinal) ^ ℵ₀ ≤ 2 ^ ℵ₀ := by
    calc (3 : Cardinal) ^ ℵ₀ ≤ (2 ^ ℵ₀) ^ ℵ₀ := by
          apply power_le_power_right
          exact (natCast_lt_aleph0 (n := 3)).le.trans (cantor ℵ₀).le
      _ = 2 ^ (ℵ₀ * ℵ₀) := by rw [power_mul]
      _ = 2 ^ ℵ₀ := by rw [aleph0_mul_aleph0]
  exact absurd this (not_lt.mpr h3)

/-!
# On paper
Take $\kappa = \aleph_0 > 0$. We have $3 < \aleph_0 < 2^{\aleph_0}$, and raising to a fixed power is monotone, so
$$3^{\aleph_0} \le \left(2^{\aleph_0}\right)^{\aleph_0} = 2^{\aleph_0 \cdot \aleph_0} = 2^{\aleph_0},$$
using $(\mu^\lambda)^\kappa = \mu^{\lambda\kappa}$ and $\aleph_0 \cdot \aleph_0 = \aleph_0$. So $2^{\aleph_0} < 3^{\aleph_0}$ fails, and the statement is false.
-/
