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
id: propositional.show
title: Saying what you mean
new_tactics: show
goal_form: intro hp
---

# Intro

`show` restates the goal in a form that is equal to it by definition. On a goal `¬a`,

```
show a → False
```

makes the implication visible. It also tells a reader what is proved next.
-/

/-- If $p$ is true, then $\neg\neg p$ is true. -/
theorem propositional_show (p : Prop) :
    p → ¬¬p := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "The goal hides its structure. What does `¬¬p` mean by definition?"
  hint (hidden := true) "`¬¬p` means `¬p → False`. Restate it with `show`."
  hint (hidden := true) "Try `show ¬p → False`."
  show ¬p → False
  hint "What is the shape of the goal now?"
  hint (hidden := true) "An implication. Assume its hypothesis."
  hint (hidden := true) "Try `intro hnp`."
  intro hnp
  hint "You have `¬p` and `p`. How do they give `False`?"
  hint (hidden := true) "Try `exact hnp hp`."
  exact hnp hp

/-!
# Conclusion

The converse, from `¬¬p` to `p`, is true too. It needs a principle not yet in your inventory.

# On paper

Assume $p$. By definition, $\neg\neg p$ means that $\neg p$ leads to a contradiction. So suppose $\neg p$. Together with $p$ this is a contradiction. Hence $\neg\neg p$.
-/
