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
id: cardinal-arithmetic.power-add
title: A law of exponents
disabled_tactics: simp norm_num ring
new_theorems: Equiv.sumArrowEquivProdArrow
disabled_theorems: Cardinal.power_add
---

# Intro

`a ^ (b + c) = a ^ b · a ^ c`. As a bijection: a function on the disjoint union `β ⊕ γ` is the
same as a pair of functions, one on `β` and one on `γ`:

    Equiv.sumArrowEquivProdArrow β γ α : (β ⊕ γ → α) ≃ (β → α) × (γ → α)
-/

open Cardinal

/-- $|\alpha|^{|\beta| + |\gamma|} = |\alpha|^{|\beta|} \cdot |\alpha|^{|\gamma|}$. -/
theorem cardinal_arithmetic_power_add {α β γ : Type} :
    #α ^ (#β + #γ) = #α ^ #β * #α ^ #γ := by
  hint "Unfold the sum in the exponent first, then the three powers, then the product."
  hint (hidden := true) "`rw [Cardinal.add_def, Cardinal.power_def, Cardinal.power_def,
    Cardinal.power_def, Cardinal.mul_def]`."
  rw [Cardinal.add_def, Cardinal.power_def, Cardinal.power_def, Cardinal.power_def,
    Cardinal.mul_def]
  hint (hidden := true) "`exact Cardinal.mk_congr (Equiv.sumArrowEquivProdArrow β γ α)`."
  exact Cardinal.mk_congr (Equiv.sumArrowEquivProdArrow β γ α)

/-!
# Conclusion

Mathlib's name for this law is `Cardinal.power_add`. It is unlocked from now on.
-/
