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
id: propositional.and-intro
title: Proving "and"
new_tactics: constructor
new_definitions: And
goal_form: intro hp hq
---

# Intro

A *conjunction* $p \wedge q$ ("p and q") is true when both $p$ and $q$ are true.

To prove $p \wedge q$, prove $p$ and then prove $q$.

```
constructor
```

splits the goal `p ∧ q` into two goals, `p` and `q`, shown one at a time.

Type `\and` for ∧.
-/

/-- If $p$ is true and $q$ is true, then $p \wedge q$ is true. -/
theorem propositional_and_intro (p q : Prop) :
    p → q → p ∧ q := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp hq`."
  intro hp hq
  hint "The goal is a conjunction. What does proving one take?"
  hint (hidden := true) "Split it in two. Try `constructor`."
  constructor
  · hint "Now the goal is just `p`. Which hypothesis proves it?"
    hint (hidden := true) "Try `exact hp`."
    exact hp
  · hint "Which hypothesis proves `q`?"
    hint (hidden := true) "Try `exact hq`."
    exact hq

/-!
# Conclusion

The shortcut `exact ⟨hp, hq⟩` builds the pair in one step. The `·` in the sample solution
(type `\.`) marks each goal of the split.

# On paper

We are given $p$ and $q$. A conjunction holds when both of its conjuncts hold, and here both are hypotheses. Hence $p \wedge q$.
-/
