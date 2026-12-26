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
goal_form: intro hR a
---

# Intro

**Definition.** Let $R$ be an equivalence relation on $X$. The *equivalence class* of $a$ is the
set of everything related to $a$:
$$[a] = \{x \in X \mid x \mathrel{R} a\}$$
For congruence mod $3$, $[1] = \{\dots, -2, 1, 4, 7, \dots\}$. Here it is `cls R a = {x | R x a}`,
so `x ∈ cls R a` means `R x a`. From `hR : Equivalence R` you get

```
hR.refl x : R x x
hR.symm   : R x y → R y x
hR.trans  : R x y → R y z → R x z
```
-/

/-- The equivalence class of `a`: all elements related to `a`. -/
def cls {α : Type*} (R : α → α → Prop) (a : α) : Set α := {x | R x a}

/-- Every element lies in its own equivalence class. -/
theorem eqrel_mem_cls {X : Type*} (R : X → X → Prop) :
    Equivalence R → ∀ a : X, a ∈ cls R a := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hR a`."
  intro hR a
  hint "What does `a ∈ cls R a` mean?"
  hint (hidden := true) "It means `R a a`: reflexivity."
  hint (hidden := true) "Try `exact hR.refl a`."
  exact hR.refl a

/-!
# Conclusion

So no class is empty, and every element lies in some class.

# On paper
By definition, $a \in [a]$ means $a \sim a$, which holds because $\sim$ is reflexive.
-/
