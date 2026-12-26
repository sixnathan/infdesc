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
id: orders.transitivity
title: Chains of inequalities
new_theorems: le_trans
new_definitions: PartialOrder
disabled_tactics: simp
blocked_theorems: le_imp_le_of_le_of_le ge_imp_ge_of_le_of_le
goal_form: intro h1 h2 h3
---

# Intro

**Definition.** A *partial order* on `α` is a relation `≤` that is reflexive (`a ≤ a`),
antisymmetric and transitive. `[PartialOrder α]` provides one. Transitivity:

```
le_trans : a ≤ b → b ≤ c → a ≤ c
```

So `le_trans h1 h2 : a ≤ c` for `h1 : a ≤ b` and `h2 : b ≤ c`.
-/

/-- In a partial order, $a \le b \le c \le d$ implies $a \le d$. -/
theorem orders_transitivity {α : Type} [PartialOrder α] (a b c d : α) :
    a ≤ b → b ≤ c → c ≤ d → a ≤ d := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h1 h2 h3`."
  intro h1 h2 h3
  hint "Go from `a` to `d` one step at a time."
  hint (hidden := true) "`le_trans {h1} {h2}` proves `a ≤ c`. Chain once more."
  hint (hidden := true) "Try `exact le_trans (le_trans {h1} {h2}) {h3}`."
  exact le_trans (le_trans h1 h2) h3

/-!
# Conclusion

Backwards works too: `apply le_trans h1` leaves `b ≤ d`.

# On paper
From $a \le b$ and $b \le c$, transitivity gives $a \le c$. Applying transitivity again to $a \le c$ and $c \le d$ gives $a \le d$.
-/
