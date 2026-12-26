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
id: gym-drills.bezout-72-15
title: 72x + 15y = 3
difficulty: 1
tags: gcd diophantine number-theory
needs: division
---
-/

/-- There are integers $x, y$ with $72x + 15y = 3$. -/
theorem drill_bezout_72_15 : ∃ x y : ℤ, 72 * x + 15 * y = 3 := by
  hint (hidden := true) "Run Euclid's algorithm on 72 and 15 and substitute back."
  hint (hidden := true) "With concrete `x` and `y`, `norm_num` checks the equation."
  hint (hidden := true) "Try `use -1, 5`."
  use -1, 5
  norm_num

/-!
# On paper
Euclid's algorithm: $72 = 4 \cdot 15 + 12$, $15 = 1 \cdot 12 + 3$, $12 = 4 \cdot 3 + 0$, so $\gcd(72, 15) = 3$. Substituting the remainders back from the last nontrivial step gives $72 \cdot (-1) + 15 \cdot 5 = 3$. So $x = -1$, $y = 5$ work.
-/
