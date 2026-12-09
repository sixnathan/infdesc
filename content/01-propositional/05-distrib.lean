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
id: propositional.distrib
title: Nested patterns
---

# Intro

"And" distributes over "or", just like multiplication distributes over addition.

Patterns can be nested. If `h : p ∧ (q ∨ r)`, then

```
obtain ⟨hp, hq | hr⟩ := h
```

takes the "and" apart *and* splits the "or" in one step, giving two goals: one with `hp` and
`hq`, one with `hp` and `hr`.

Remember that the goal here is an implication, so begin with `intro`.
-/

/-- $p \wedge (q \vee r)$ implies $(p \wedge q) \vee (p \wedge r)$. -/
theorem propositional_distrib (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  hint "The goal is an implication. Assume its left side with `intro h`."
  intro h
  hint "Now take `h` apart. You can do it in one line with a nested pattern."
  hint (hidden := true) "Try `obtain ⟨hp, hq | hr⟩ := h`."
  obtain ⟨hp, hq | hr⟩ := h
  · hint (hidden := true) "Try `left`, then `constructor`."
    left
    constructor
    · exact hp
    · exact hq
  · right
    constructor
    · exact hp
    · exact hr

/-!
# Conclusion

Notice how the shape of the proof follows the shape of the statement: an implication gave an
`intro`, the hypothesis gave an `obtain`, and the goal gave `left`/`right` and `constructor`.
Most proofs in this world can be found by reading the goal and the hypotheses like this.
-/
