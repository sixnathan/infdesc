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
id: gym-number-theory.linear-diophantine
title: "All solutions of 3x + 5y = 1"
difficulty: 2
tags: diophantine
needs: division
---
-/

/-- The integer solutions of $3x + 5y = 1$ are exactly $x = 2 + 5t$, $y = -1 - 3t$ with $t \in \mathbb{Z}$. -/
theorem gym_nt_linear_diophantine (x y : ℤ) :
    3 * x + 5 * y = 1 ↔ ∃ t : ℤ, x = 2 + 5 * t ∧ y = -1 - 3 * t := by
  hint (hidden := true) "Subtract the particular solution $(2, -1)$: $3(x - 2) = -5(y + 1)$, so $5 \\mid x - 2$. Take $t = (x - 2)/5$."
  hint (hidden := true) "For `→`, after `use (x - 2) / 5` the rest is linear arithmetic with division by a constant."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h
    use (x - 2) / 5
    omega
  · rintro ⟨t, rfl, rfl⟩
    ring

/-!
# On paper
If $x = 2 + 5t$ and $y = -1 - 3t$ then $3x + 5y = 6 + 15t - 5 - 15t = 1$. Conversely let $3x + 5y = 1$. Since
$3 \cdot 2 + 5 \cdot (-1) = 1$, subtracting gives $3(x - 2) = -5(y + 1)$. So $5 \mid 3(x - 2)$, and as
$\gcd(5, 3) = 1$, $5 \mid x - 2$: write $x - 2 = 5t$. Then $15t = -5(y + 1)$, so $y = -1 - 3t$.
-/
