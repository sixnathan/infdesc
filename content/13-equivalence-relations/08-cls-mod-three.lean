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

Mod `3` there are three classes: remainder `0`, `1` and `2`. Your result from the previous levels
is in your inventory:

```
cls_eq_of_rel R hR a b : R a b → cls R a = cls R b
```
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
  hint "Which result in your inventory proves two classes equal?"
  hint (hidden := true) "`apply cls_eq_of_rel` leaves two goals."
  hint (hidden := true) "Try `apply cls_eq_of_rel`."
  apply cls_eq_of_rel
  · hint "You proved this relation is an equivalence in an earlier level."
    hint (hidden := true) "It's `cong_equivalence`, with `n = 3`."
    hint (hidden := true) "Try `exact cong_equivalence 3`."
    exact cong_equivalence 3
  · hint "Which multiple of `3` is `7 - 1`?"
    hint (hidden := true) "`7 - 1 = 3 * 2`."
    hint (hidden := true) "Try `use 2` and then `norm_num`."
    use 2
    norm_num

/-!
# Conclusion

Writing `[a]` for the class of `a`, the classes mod `3` are `[0]`, `[1]` and `[2]`, with
`[7] = [1]`. Mathlib calls this set `ZMod 3`.

# On paper
Let $a \sim b$ mean $3 \mid a - b$. This is an equivalence relation on $\mathbb{Z}$ (congruence modulo $3$). By the previous result, related elements have equal classes, so it suffices to show $7 \sim 1$. Indeed $7 - 1 = 6 = 3 \cdot 2$, so $3 \mid 7 - 1$. Hence $[7] = [1]$.
-/
