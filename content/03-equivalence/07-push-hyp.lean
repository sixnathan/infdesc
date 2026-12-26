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
id: equivalence.push-hyp
title: Pushing negations
new_tactics: push
disabled_tactics: tauto
blocked_theorems: Classical.not_forall not_exists
goal_form: intro h
---

# Intro

The book negates a statement by moving `¬` inwards, step by step: `¬ ∀ x, P x` becomes
`∃ x, ¬ P x`, `¬(p → q)` becomes `p ∧ ¬q`, and so on.

```
push Not at h'
```

applies these rules to `h'` until each `¬` sits next to a basic statement. Plain `push Not`
works on the goal.
-/

variable (α β : Type) (R : α → β → Prop)

/-- If it is not the case that every $x$ has some $y$ with $R(x, y)$, then some $x$ has
$\neg R(x, y)$ for all $y$. -/
theorem equivalence_push_hyp :
    (¬ ∀ x, ∃ y, R x y) → ∃ x, ∀ y, ¬ R x y := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Can you make `h` look more like the goal?"
  hint (hidden := true) "Push the negation in `h` all the way in."
  hint (hidden := true) "Try `push Not at h`."
  push Not at h
  hint "Compare `h` with the goal."
  hint (hidden := true) "Try `exact h`."
  exact h

/-!
# Conclusion

Each `¬` that passed a quantifier flipped it, `∀` to `∃` and `∃` to `∀`. You proved both rules
by hand in the previous world.

# On paper

Move the negation inwards one quantifier at a time. The statement $\neg \forall x, \exists y, R(x, y)$ is equivalent to $\exists x, \neg \exists y, R(x, y)$, by the rule for negating a universal statement. That is equivalent to $\exists x, \forall y, \neg R(x, y)$, by the rule for negating an existential statement. So the hypothesis is equivalent to the conclusion, and the conclusion holds.
-/
