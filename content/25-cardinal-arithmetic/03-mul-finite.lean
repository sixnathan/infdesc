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
id: cardinal-arithmetic.mul-finite
title: Multiplying cardinals
disabled_tactics: simp norm_num ring
new_theorems: Cardinal.mul_def
---

# Intro

The product of two cardinals is the size of a Cartesian product:

```
Cardinal.mul_def α β : #α * #β = #(α × β)
```
-/

open Cardinal

/-- $|[2] \times [3]| = 6$. -/
theorem cardinal_arithmetic_mul_finite : #(Fin 2 × Fin 3) = 6 := by
  hint "Have you computed something similar before?"
  hint (hidden := true) "Same plan as for the sum, with `Cardinal.mul_def`."
  hint (hidden := true) "Try `rw [← Cardinal.mul_def, Cardinal.mk_fin, Cardinal.mk_fin]`, then `norm_cast`."
  rw [← Cardinal.mul_def, Cardinal.mk_fin, Cardinal.mk_fin]
  norm_cast

/-!
# On paper
By the definition of cardinal multiplication, $|[2] \times [3]| = |[2]| \cdot |[3]| = 2 \cdot 3$, and on finite sets this agrees with multiplication of natural numbers, so it is $6$. Concretely, $(i, j) \mapsto 3(i - 1) + j$ is a bijection $[2] \times [3] \to [6]$: the pairs with $i = 1$ fill $\{1, 2, 3\}$ and those with $i = 2$ fill $\{4, 5, 6\}$.
-/
