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
id: orders.antisymmetry
title: Going round in a circle
new_theorems: LE.le.antisymm
disabled_tactics: simp
goal_form: intro h1 h2 h3
---

# Intro

To prove two elements equal, show each is below the other:

```
LE.le.antisymm : a ≤ b → b ≤ a → a = b
```

The name allows *dot notation*: `h1.antisymm h2 : a = b`.

> Mathlib also calls it `le_antisymm`.
-/

/-- In a partial order, if $a \le b \le c \le a$ then $a = b$. -/
theorem orders_antisymmetry {α : Type} [PartialOrder α] (a b c : α) :
    a ≤ b → b ≤ c → c ≤ a → a = b := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h1 h2 h3`."
  intro h1 h2 h3
  hint "How do you prove two elements of a partial order equal?"
  hint (hidden := true) "Try `apply LE.le.antisymm`."
  apply LE.le.antisymm
  · hint "This one is a hypothesis."
    hint (hidden := true) "Try `exact {h1}`."
    exact h1
  · hint "Go the long way round, via `c`."
    hint (hidden := true) "Try `exact le_trans {h2} {h3}`."
    exact le_trans h2 h3

/-!
# Conclusion

Antisymmetry is the order version of proving two sets equal by double containment.

# On paper
By antisymmetry it suffices to show $a \le b$ and $b \le a$. The first is a hypothesis. For the second, $b \le c$ and $c \le a$ give $b \le a$ by transitivity. Hence $a = b$.
-/
