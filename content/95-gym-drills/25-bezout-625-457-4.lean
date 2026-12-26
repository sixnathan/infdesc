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
id: gym-drills.bezout-625-457-4
title: 625x + 457y = 4
difficulty: 2
tags: gcd diophantine number-theory
needs: division
---
-/

/-- There are integers $x, y$ with $625x + 457y = 4$. -/
theorem drill_bezout_625_457_4 : ∃ x y : ℤ, 625 * x + 457 * y = 4 := by
  hint (hidden := true) "Run Euclid's algorithm on 625 and 457 and substitute back; then scale by 4."
  hint (hidden := true) "With concrete `x` and `y`, `norm_num` checks the equation."
  hint (hidden := true) "Try `use -272, 372`."
  use -272, 372
  norm_num

/-!
# On paper
Euclid's algorithm: $625 = 1 \cdot 457 + 168$, $457 = 2 \cdot 168 + 121$, $168 = 1 \cdot 121 + 47$, $121 = 2 \cdot 47 + 27$, $47 = 1 \cdot 27 + 20$, $27 = 1 \cdot 20 + 7$, $20 = 2 \cdot 7 + 6$, $7 = 1 \cdot 6 + 1$, $6 = 6 \cdot 1 + 0$, so $\gcd(625, 457) = 1$. Substituting the remainders back from the last nontrivial step gives $625 \cdot (-68) + 457 \cdot 93 = 1$; multiplying by $4$, $625 \cdot (-272) + 457 \cdot 372 = 4$. So $x = -272$, $y = 372$ work.
-/
