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

Patterns can be nested. If `h : a ∧ (b ∨ c)`, then

```
obtain ⟨ha, hb | hc⟩ := h
```

takes the "and" apart *and* splits the "or" in one step, giving two goals: one with `ha` and
`hb`, one with `ha` and `hc`.
-/

/-- $p \wedge (q \vee r)$ implies $(p \wedge q) \vee (p \wedge r)$. -/
theorem propositional_distrib (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  hint "What is the shape of the goal?"
  hint (hidden := true) "The goal is an implication. Assume its left side with `intro h`."
  intro h
  hint "What can you get out of `h`?"
  hint (hidden := true) "Take `h` apart. You can do it in one line with a nested pattern."
  hint (hidden := true) "Try `obtain ⟨hp, hq | hr⟩ := h`."
  obtain ⟨hp, hq | hr⟩ := h
  · hint "In this case you know `p` and `q`. Which side of the goal can you prove?"
    hint (hidden := true) "Try `left`, then `constructor`."
    left
    constructor
    · exact hp
    · exact hq
  · hint "In this case you know `p` and `r`. Which side of the goal can you prove?"
    hint (hidden := true) "Try `right`, then `constructor`."
    right
    constructor
    · exact hp
    · exact hr

/-!
# Conclusion

Notice how the shape of the proof follows the shape of the statement: an implication gave an
`intro`, the hypothesis gave an `obtain`, and the goal gave `left`/`right` and `constructor`.
Most proofs in this world can be found by reading the goal and the hypotheses like this.
-/
