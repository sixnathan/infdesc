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
id: gym-drills.bezout-42-25
title: 42x + 25y = 1
difficulty: 1
tags: number-theory gcd
---
-/

/-- There are integers $x, y$ with $42x + 25y = 1$. -/
theorem drill_bezout_42_25 : ∃ x y : ℤ, 42 * x + 25 * y = 1 := by
  hint (hidden := true) "Run Euclid's algorithm on 42 and 25 and substitute back."
  hint (hidden := true) "With concrete `x` and `y`, `norm_num` checks the equation."
  hint (hidden := true) "Try `use 3, -5`."
  use 3, -5
  norm_num

/-!
# On paper
Euclid's algorithm: $42 = 1 \cdot 25 + 17$, $25 = 1 \cdot 17 + 8$, $17 = 2 \cdot 8 + 1$, $8 = 8 \cdot 1 + 0$, so $\gcd(42, 25) = 1$. Substituting the remainders back from the last nontrivial step gives $42 \cdot 3 + 25 \cdot (-5) = 1$. So $x = 3$, $y = -5$ work.
-/
