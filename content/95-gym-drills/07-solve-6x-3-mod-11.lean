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
id: gym-drills.solve-6x-3-mod-11
title: Solve 6x = 3 modulo 11
difficulty: 1
tags: congruences number-theory
needs: modular
---
-/

/-- There is a natural number $x$ with $6x \equiv 3 \pmod{11}$. -/
theorem drill_solve_6x_3_mod_11 : ∃ x : ℕ, 6 * x ≡ 3 [MOD 11] := by
  hint (hidden := true) "Find an inverse of 6 modulo 11 and multiply 3 by it."
  hint (hidden := true) "Once `x` is concrete, the congruence is a computation: `decide`."
  hint (hidden := true) "Try `use 6`."
  use 6
  decide

/-!
# On paper
Since $6 \cdot 2 = 12 \equiv 1 \pmod{11}$, $2$ is an inverse of $6$ modulo $11$. Take $x = 2 \cdot 3 \bmod 11 = 6$. Indeed $6 \cdot 6 = 36 = 3 \cdot 11 + 3$, so $6x \equiv 3 \pmod{11}$.
-/
