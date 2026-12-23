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
id: orders.absorption
title: Absorption
new_theorems: le_rfl
disabled_tactics: simp norm_num
---

# Intro

The *absorption laws* link the two operations:
$$a \sqcup (a \sqcap b) = a, \qquad a \sqcap (a \sqcup b) = a.$$
You also need reflexivity:

```
le_rfl : a ≤ a
```
-/

/-- In a lattice, $a \sqcup (a \sqcap b) = a$. -/
theorem orders_absorption {α : Type} [Lattice α] (a b : α) : a ⊔ (a ⊓ b) = a := by
  hint "An equation in a partial order: how do you prove it?"
  hint (hidden := true) "Try `apply LE.le.antisymm`."
  apply LE.le.antisymm
  · hint "A supremum is below `a` if both parts are. One part is `a`."
    hint (hidden := true) "Try `exact sup_le le_rfl inf_le_left`."
    exact sup_le le_rfl inf_le_left
  · hint "`a` is one part of the supremum."
    hint (hidden := true) "Try `exact le_sup_left`."
    exact le_sup_left

/-!
# Conclusion

Mathlib calls the absorption laws `sup_inf_self` and `inf_sup_self`. They join your inventory now.

# On paper
By antisymmetry we prove both inequalities. Since $a \le a$ and $a ⊓ b \le a$, the element $a$ is an upper bound of $a$ and $a ⊓ b$; as $a ⊔ (a ⊓ b)$ is their least upper bound, $a ⊔ (a ⊓ b) \le a$. Conversely, $a \le a ⊔ (a ⊓ b)$ because a supremum is an upper bound of each of its arguments. Hence $a ⊔ (a ⊓ b) = a$.
-/
