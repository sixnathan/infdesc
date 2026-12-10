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
id: cardinal-arithmetic.distrib
title: Distributivity
disabled_tactics: simp norm_num ring
new_theorems: Equiv.prodSumDistrib
disabled_theorems: mul_add
blocked_theorems: left_distrib Distrib.left_distrib LeftDistribClass.left_distrib Semiring.left_distrib NonUnitalNonAssocSemiring.left_distrib
---

# Intro

`α × (β ⊕ γ)` and `(α × β) ⊕ (α × γ)` are in bijection: a pair `(a, x)` where `x` is tagged
"from `β`" or "from `γ`" is the same information as a pair from `α × β` or a pair from `α × γ`.

    Equiv.prodSumDistrib α β γ : α × (β ⊕ γ) ≃ α × β ⊕ α × γ

Remember that `rw` rewrites the first match it finds each time.
-/

open Cardinal

/-- $|\alpha| \cdot (|\beta| + |\gamma|) = |\alpha| \cdot |\beta| + |\alpha| \cdot |\gamma|$. -/
theorem cardinal_arithmetic_distrib {α β γ : Type} : #α * (#β + #γ) = #α * #β + #α * #γ := by
  hint "As in the commutativity levels: unfold until both sides are cardinalities of types."
  hint (hidden := true) "There are several sums and products to unfold. Start with
    `rw [Cardinal.add_def]` and repeat `Cardinal.add_def` and `Cardinal.mul_def` until no `+` or `*`
    is left."
  hint (hidden := true) "`rw [Cardinal.add_def, Cardinal.mul_def, Cardinal.mul_def,
    Cardinal.mul_def, Cardinal.add_def]`."
  rw [Cardinal.add_def, Cardinal.mul_def, Cardinal.mul_def, Cardinal.mul_def, Cardinal.add_def]
  hint "Now you need a bijection between the two types."
  hint (hidden := true) "`exact Cardinal.mk_congr (Equiv.prodSumDistrib α β γ)`."
  exact Cardinal.mk_congr (Equiv.prodSumDistrib α β γ)

/-!
# Conclusion

Cardinal arithmetic satisfies the familiar laws of a commutative semiring.
-/
