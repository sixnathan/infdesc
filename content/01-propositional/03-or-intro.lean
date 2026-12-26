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
id: propositional.or-intro
title: Proving "or"
new_tactics: left right
new_definitions: Or
goal_form: intro hp
---

# Intro

A *disjunction* $p \vee q$ ("p or q") is true when at least one side is true, possibly both.

To prove $p \vee q$, prove $p$, or prove $q$. Pick the
side you can prove.

```
left
```

turns the goal `p ∨ q` into `p`, and `right` turns it into `q`.

Type `\or` for ∨.
-/

/-- If $p$ is true, then both $q \vee p$ and $p \vee r$ are true. -/
theorem propositional_or_intro (p q r : Prop) :
    p → (q ∨ p) ∧ (p ∨ r) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "What is the outermost connective of the goal?"
  hint (hidden := true) "A conjunction, so split it into two goals."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Which side of `q ∨ p` can you prove?"
    hint (hidden := true) "You know `p`, which is the right side."
    hint (hidden := true) "Try `right`, then `exact hp`."
    right
    exact hp
  · hint "Which side of `p ∨ r` can you prove?"
    hint (hidden := true) "This time `p` is on the left."
    hint (hidden := true) "Try `left`, then `exact hp`."
    left
    exact hp

/-!
# Conclusion

After `left` you must prove the left side, even if it is false. If you get stuck, delete the
line and choose again.

# On paper

Assume $p$. We prove each conjunct of $(q \vee p) \wedge (p \vee r)$. The disjunction $q \vee p$ holds because its right disjunct $p$ is true. The disjunction $p \vee r$ holds because its left disjunct $p$ is true. Having proved both conjuncts, we conclude $(q \vee p) \wedge (p \vee r)$.
-/
