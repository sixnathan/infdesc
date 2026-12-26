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
goal_form: intro h a ha
---

# Intro

To use a universal hypothesis for one object, replace it by that instance.

```
specialize h b
```

turns `h : ∀ y, R y` into `h : R b`.
-/

variable (α : Type) (P Q : α → Prop)

/-- If every $x$ with $P(x)$ satisfies $Q(x)$, and $P(a)$ holds, then $Q(a)$ holds. -/
theorem quantifiers_specialize :
    (∀ x, P x → Q x) → ∀ a : α, P a → Q a := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h a ha`."
  intro h a ha
  hint "`h` talks about every `x`. Which object does the goal care about?"
  hint (hidden := true) "Specialise `h` to `a`."
  hint (hidden := true) "Try `specialize h a`."
  specialize h a
  hint "`h` is now an implication. Can you prove its hypothesis?"
  hint (hidden := true) "Apply `h` to `ha`."
  hint (hidden := true) "Try `exact h ha`."
  exact h ha

/-!
# Conclusion

`specialize` replaces `h`. To keep the general statement, write `have ha' := h a` instead. And
`exact h a ha` does everything in one step.

# On paper

Assume $P(x) \Rightarrow Q(x)$ for every $x$, and $P(a)$. Taking $x = a$ in the hypothesis gives $P(a) \Rightarrow Q(a)$. Since $P(a)$ holds, $Q(a)$ follows by modus ponens.
-/
