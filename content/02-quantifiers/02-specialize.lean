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
id: quantifiers.specialize
title: Specialising
new_tactics: specialize
disabled_tactics: tauto
---

# Intro

When you want to use a universal hypothesis for one particular object, you can replace it by
that instance. If `h : ∀ y, R y` and `b` is an object, then

```
specialize h b
```

turns `h` into `h : R b`.
-/

variable (α : Type) (P Q : α → Prop)

/-- If every $x$ with $P(x)$ satisfies $Q(x)$, and $P(a)$ holds, then $Q(a)$ holds. -/
theorem quantifiers_specialize (h : ∀ x, P x → Q x) (a : α) (ha : P a) : Q a := by
  hint "`h` talks about every `x`. Which particular object does the goal care about?"
  hint (hidden := true) "Specialise `h` to the object `a`."
  hint (hidden := true) "Try `specialize h a`."
  specialize h a
  hint "Now `h` is an ordinary implication. Do you have a proof of its hypothesis?"
  hint (hidden := true) "Apply `h` to `ha`."
  hint (hidden := true) "Try `exact h ha`."
  exact h ha

/-!
# Conclusion

`specialize` replaces the general hypothesis, so afterwards the original `∀` statement is
gone. If you still need it, use `have ha' := h a` instead, which keeps `h`. And as in the
last level, `exact h a ha` would have done everything in one step.
-/
