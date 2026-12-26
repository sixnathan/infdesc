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
id: gym-book-4.infinite-powers-of-aleph0
title: "Infinite powers of aleph-null"
difficulty: 2
tags: cardinal-arithmetic
needs: cardinal-arithmetic
goal_form: intro h
---
-/

open Cardinal

/-- If $\kappa \ge \aleph_0$, then $\aleph_0^\kappa > \aleph_0$. (Book, Exercise 10.E.52) -/
theorem book4_infinite_powers_of_aleph0 (κ : Cardinal.{0}) :
    ℵ₀ ≤ κ → ℵ₀ < ℵ₀ ^ κ := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Chain $\\aleph_0 \\le \\kappa < 2^\\kappa \\le \\aleph_0^\\kappa$."
  hint (hidden := true) "`cantor κ : κ < 2 ^ κ`; `power_le_power_right` with `2 ≤ ℵ₀`, which follows from `natCast_lt_aleph0`."
  hint (hidden := true) "Try `calc ℵ₀ ≤ κ := h`."
  calc ℵ₀ ≤ κ := h
    _ < 2 ^ κ := cantor κ
    _ ≤ ℵ₀ ^ κ := power_le_power_right (natCast_lt_aleph0 (n := 2)).le

/-!
# On paper
By hypothesis $\aleph_0 \le \kappa$, and by Cantor's theorem $\kappa < 2^\kappa$. Since $2 \le \aleph_0$ and $\mu \mapsto \mu^\kappa$ is monotone, $2^\kappa \le \aleph_0^\kappa$. Hence $\aleph_0 < \aleph_0^\kappa$: the conclusion always holds.
-/
