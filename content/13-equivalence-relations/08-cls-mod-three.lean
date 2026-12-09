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
id: equivalence-relations.cls-mod-three
title: Congruence classes
new_theorems: cls_eq_of_rel
disabled_tactics: decide omega
---

# Intro

For congruence mod `3`, the classes are the three sets of integers with remainder `0`, `1`
and `2`. So `7` and `1` should have the same class.

`apply cls_eq_of_rel` reduces the goal to two: that the relation is an equivalence (your
`cong_equivalence 3`), and that `3 ∣ 7 - 1`.
-/

/-- The equivalence class of `a`: all elements related to `a`. -/
def cls {α : Type*} (R : α → α → Prop) (a : α) : Set α := {x | R x a}

lemma cls_eq_of_rel {α : Type*} (R : α → α → Prop) (hR : Equivalence R) (a b : α)
    (h : R a b) : cls R a = cls R b := by
  ext x
  constructor
  · intro hx
    exact hR.trans hx h
  · intro hx
    exact hR.trans hx (hR.symm h)

/-- Modulo $3$, the class of $7$ equals the class of $1$. -/
theorem eqrel_cls_mod_three :
    cls (fun a b : ℤ => 3 ∣ a - b) 7 = cls (fun a b : ℤ => 3 ∣ a - b) 1 := by
  hint "`apply cls_eq_of_rel`."
  apply cls_eq_of_rel
  · hint (hidden := true) "`exact cong_equivalence 3`"
    exact cong_equivalence 3
  · hint "Show `3 ∣ 7 - 1`."
    hint (hidden := true) "`use 2` and then `norm_num`."
    use 2
    norm_num

/-!
# Conclusion

Writing `[a]` for the class of `a`, the set of classes mod `3` is `{[0], [1], [2]}`, with
`[7] = [1]`, `[-1] = [2]`, and so on. Mathlib calls this set `ZMod 3`.
-/
