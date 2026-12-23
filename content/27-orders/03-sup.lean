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
id: orders.sup
title: Least upper bounds
new_theorems: le_sup_left le_sup_right sup_le
new_definitions: Lattice
disabled_tactics: simp norm_num
---

# Intro

**Definition.** The *supremum* $a \sqcup b$ is the least upper bound of $a$ and $b$. In a
*lattice*, `[Lattice α]`, every pair has a supremum and an infimum.

```
le_sup_left : a ≤ a ⊔ b
le_sup_right : b ≤ a ⊔ b
sup_le : a ≤ c → b ≤ c → a ⊔ b ≤ c
```

Type `\sup` for ⊔.
-/

/-- In a lattice, $a \sqcup b \le b \sqcup a$. -/
theorem orders_sup {α : Type} [Lattice α] (a b : α) : a ⊔ b ≤ b ⊔ a := by
  hint "The left side is the least upper bound. What must `b ⊔ a` be?"
  hint (hidden := true) "Show `b ⊔ a` bounds `a` and `b`. Try `apply sup_le`."
  apply sup_le
  · hint "Is `a` below `b ⊔ a`? Which `le_sup` lemma says so?"
    hint (hidden := true) "Try `exact le_sup_right`."
    exact le_sup_right
  · hint "Is `b` below `b ⊔ a`? Which `le_sup` lemma says so?"
    hint (hidden := true) "Try `exact le_sup_left`."
    exact le_sup_left

/-!
# Conclusion

The typical lattice argument: to bound a supremum from above, bound each piece.

# On paper
Since $a ⊔ b$ is the *least* upper bound of $a$ and $b$, it is below every upper bound of $a$ and $b$. So it suffices to show that $b ⊔ a$ is an upper bound of $a$ and $b$, that is, $a \le b ⊔ a$ and $b \le b ⊔ a$. Both hold because $b ⊔ a$ is an upper bound of $b$ and $a$. Hence $a ⊔ b \le b ⊔ a$.
-/
