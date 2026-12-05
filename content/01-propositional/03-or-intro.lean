import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases

/-!
---
id: propositional.or-intro
title: Proving "or"
new_tactics: left right
new_definitions: Or
---

# Intro

A *disjunction* `p ∨ q` (read "p or q") is true when at least one of `p`, `q` is true. In
mathematics "or" is always inclusive: both may be true.

**Strategy (proving a disjunction).** To prove `p ∨ q`, it is enough to prove `p`, or it is
enough to prove `q`. You pick the side you can prove.

In Lean, `left` changes the goal `p ∨ q` into `p`, and `right` changes it into `q`.
To type `∨`, write `\or`.

In this level the goal is a conjunction of two disjunctions, so you will use everything you
have learned so far.
-/

/-- If $p$ is true, then both $q \vee p$ and $p \vee r$ are true. -/
theorem propositional_or_intro (p q r : Prop) (hp : p) : (q ∨ p) ∧ (p ∨ r) := by
  hint "The goal is a conjunction, so start by splitting it."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "You know `p`, which is the *right* side of `q ∨ p`."
    hint (hidden := true) "Try `right`, then `exact hp`."
    right
    exact hp
  · hint "This time `p` is on the *left*."
    hint (hidden := true) "Try `left`, then `exact hp`."
    left
    exact hp

/-!
# Conclusion

Be careful choosing a side: after `left` you are committed to proving the left part, and if
it is false you are stuck. (You can always delete the line and choose again.)
-/
