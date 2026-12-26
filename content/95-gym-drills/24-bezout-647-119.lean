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
id: gym-drills.bezout-647-119
title: 647x + 119y = 1
difficulty: 2
tags: gcd diophantine number-theory
needs: division
---
-/

/-- There are integers $x, y$ with $647x + 119y = 1$. -/
theorem drill_bezout_647_119 : ∃ x y : ℤ, 647 * x + 119 * y = 1 := by
  hint (hidden := true) "Run Euclid's algorithm on 647 and 119 and substitute back."
  hint (hidden := true) "With concrete `x` and `y`, `norm_num` checks the equation."
  hint (hidden := true) "Try `use -16, 87`."
  use -16, 87
  norm_num

/-!
# On paper
Euclid's algorithm: $647 = 5 \cdot 119 + 52$, $119 = 2 \cdot 52 + 15$, $52 = 3 \cdot 15 + 7$, $15 = 2 \cdot 7 + 1$, $7 = 7 \cdot 1 + 0$, so $\gcd(647, 119) = 1$. Substituting the remainders back from the last nontrivial step gives $647 \cdot (-16) + 119 \cdot 87 = 1$. So $x = -16$, $y = 87$ work.
-/
