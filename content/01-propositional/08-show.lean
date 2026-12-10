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
---

# Intro

Sometimes the goal is written in a way that hides its structure. The `show` tactic lets you
restate the goal in an equivalent form, as long as Lean agrees that the two forms mean the same
thing by definition.

For example, `¬a` is by definition `a → False`, so on a goal `¬a` you may write

```
show a → False
```

to make the implication visible. It is also good for readability: it tells the reader of the
proof what is being proved next.
-/

/-- If $p$ is true, then $\neg\neg p$ is true. -/
theorem propositional_show (p : Prop) (hp : p) : ¬¬p := by
  hint "The goal hides its structure. What does `¬¬p` mean by definition?"
  hint (hidden := true) "`¬¬p` means `¬p → False`. Restate the goal that way with `show`."
  hint (hidden := true) "Try `show ¬p → False`."
  show ¬p → False
  hint "What is the shape of the goal now?"
  hint (hidden := true) "It is an implication: assume its hypothesis."
  hint (hidden := true) "Try `intro hnp`."
  intro hnp
  hint "You have `¬p` and `p`. How do they combine to give `False`?"
  hint (hidden := true) "Try `exact hnp hp`."
  exact hnp hp

/-!
# Conclusion

The converse, "if `¬¬p` then `p`", is also true, but it needs a new principle. You will meet
it in a few levels.
-/
