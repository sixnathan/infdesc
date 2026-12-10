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
id: finite-sets.sum-product
title: Sums and products of finite sets
new_definitions: Sum
new_theorems: Fintype.card_sum Fintype.card_prod Fintype.card_bool
disabled_tactics: simp decide norm_num rfl tauto
---

# Intro

Finite sets are closed under building new sets:

- `α × β`, the pairs `(a, b)`, has `|α| · |β|` elements (`Fintype.card_prod α β`);
- `α ⊕ β`, the *disjoint union* (every element of `α` and every element of `β`, kept apart, even
  if `α` and `β` overlap) has `|α| + |β|` elements (`Fintype.card_sum`);
- `Bool = {true, false}` has `2` elements (`Fintype.card_bool`).

Type `⊕` as `\oplus` and `×` as `\x`. Count the elements of `(Fin 3 × Bool) ⊕ Fin 2`.
-/

/-- $|([3] \times \{\mathrm{true}, \mathrm{false}\}) \sqcup [2]| = 8$. -/
theorem finite_sets_sum_product : Fintype.card ((Fin 3 × Bool) ⊕ Fin 2) = 8 := by
  hint "Work from the outside in. What is the outermost construction?"
  hint (hidden := true) "The outermost is `⊕`, so `Fintype.card_sum` applies."
  hint (hidden := true) "Try `rw [Fintype.card_sum]`."
  rw [Fintype.card_sum]
  hint "Next layer in."
  hint (hidden := true) "Now the product: `Fintype.card_prod`."
  hint (hidden := true) "Try `rw [Fintype.card_prod]`."
  rw [Fintype.card_prod]
  hint "Only sets whose sizes you know are left."
  hint (hidden := true) "`Fintype.card_fin` and `Fintype.card_bool` give the sizes; Lean then
    checks `3 * 2 + 2 = 8` by itself."
  hint (hidden := true) "Try `rw [Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]`."
  rw [Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]

/-!
# Conclusion

This is how counting arguments are built: break a set into sums and products of sets whose sizes
you already know.
-/
