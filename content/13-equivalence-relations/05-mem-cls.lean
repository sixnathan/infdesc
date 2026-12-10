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
id: equivalence-relations.mem-cls
title: Equivalence classes
new_definitions: cls
new_theorems: Equivalence.refl Equivalence.symm Equivalence.trans
---

# Intro

The **equivalence class** of `a` is the set of everything equivalent to `a`:

    cls R a = {x | R x a}

so `x ∈ cls R a` means exactly `R x a`.

If `hR : Equivalence R`, its three properties are `hR.refl`, `hR.symm` and `hR.trans`:

    hR.refl x : R x x
    hR.symm   : R x y → R y x
    hR.trans  : R x y → R y z → R x z

First: every element belongs to its own class.
-/

/-- The equivalence class of `a`: all elements related to `a`. -/
def cls {α : Type*} (R : α → α → Prop) (a : α) : Set α := {x | R x a}

/-- Every element lies in its own equivalence class. -/
theorem eqrel_mem_cls {X : Type*} (R : X → X → Prop) (hR : Equivalence R) (a : X) :
    a ∈ cls R a := by
  hint "What does `a ∈ cls R a` mean?"
  hint (hidden := true) "It means `R a a`. Lean will see that if you `exact` a proof of
    `R a a`."
  hint (hidden := true) "Try `exact hR.refl a`."
  exact hR.refl a

/-!
# Conclusion

In particular, no equivalence class is empty, and every element is in some class.
-/
