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
id: cardinal-arithmetic.add-finite
title: Adding cardinals
disabled_tactics: simp norm_num ring
new_theorems: Cardinal.add_def Cardinal.mk_fin
---

# Intro

The sum of two cardinals is the size of a disjoint union:

    Cardinal.add_def α β : #α + #β = #(α ⊕ β)

For finite sets this is the addition principle. The cardinality of `Fin n` is the natural number
`n`, viewed as a cardinal:

    Cardinal.mk_fin n : #(Fin n) = n

Show `|[2] ⊔ [3]| = 5`.

The tactic `norm_cast` moves an equation between casts of natural numbers, such as
`(↑4 : Cardinal) = ↑1 + ↑3`, back into `ℕ`, and closes it there if it can.
-/

open Cardinal

/-- $|[2] \sqcup [3]| = 5$. -/
theorem cardinal_arithmetic_add_finite : #(Fin 2 ⊕ Fin 3) = 5 := by
  hint "You know how to compute the size of each part. Turn the disjoint union into a sum of
    cardinals."
  hint (hidden := true) "Use `Cardinal.add_def` backwards."
  hint (hidden := true) "`rw [← Cardinal.add_def]`"
  rw [← Cardinal.add_def]
  hint "Now compute `#(Fin 2)` and `#(Fin 3)`."
  hint (hidden := true) "`rw [Cardinal.mk_fin, Cardinal.mk_fin]`"
  rw [Cardinal.mk_fin, Cardinal.mk_fin]
  hint (hidden := true) "The goal is `↑2 + ↑3 = 5` among cardinals; `norm_cast` reduces it to
    `2 + 3 = 5` in `ℕ` and closes it."
  norm_cast

/-!
# Conclusion

Natural numbers sit inside the cardinals, and cardinal addition extends ordinary addition.
-/
