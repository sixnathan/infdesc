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
---

# Intro

A *conjunction* `p ∧ q` (read "p and q") is true exactly when both `p` and `q` are true.

**Strategy (proving a conjunction).** To prove `p ∧ q`, prove `p` and then prove `q`.

In Lean, the tactic `constructor` carries out this strategy: it replaces the goal `p ∧ q` with
two separate goals, `p` and `q`. You then prove them one after the other. Lean shows you
the first goal; once it is closed, the second one appears.

To type `∧`, write `\and` (or `\an`) and press space.
-/

/-- If $p$ is true and $q$ is true, then $p \wedge q$ is true. -/
theorem propositional_and_intro (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  hint "The goal is a conjunction. What do you need in order to prove one?"
  hint (hidden := true) "Split it into its two halves with `constructor`."
  constructor
  · hint "Now the goal is just `p`. Which hypothesis proves it?"
    hint (hidden := true) "Try `exact hp`."
    exact hp
  · hint "Which hypothesis proves `q`?"
    hint (hidden := true) "Try `exact hq`."
    exact hq

/-!
# Conclusion

`constructor` split one goal into two. You can write the two parts as a list with `·`
(type `\.`) to make the structure visible, as in the sample solution:

```
constructor
· exact hp
· exact hq
```

There is also a one-line shortcut: `exact ⟨hp, hq⟩` builds the proof of `p ∧ q` directly
from its two parts. (Type `⟨` and `⟩` as `\<` and `\>`.)
-/
