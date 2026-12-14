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

Patterns nest. For `h : a ∧ (b ∨ c)`,

```
obtain ⟨ha, hb | hc⟩ := h
```

splits the ∧ and the ∨ in one step. One goal gets `ha` and `hb`, the other `ha` and `hc`.
-/

/-- $p \wedge (q \vee r)$ implies $(p \wedge q) \vee (p \wedge r)$. -/
theorem propositional_distrib (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  hint "What is the shape of the goal?"
  hint (hidden := true) "An implication. Try `intro h`."
  intro h
  hint "What can you get out of `h`?"
  hint (hidden := true) "Take `h` apart in one line, with a nested pattern."
  hint (hidden := true) "Try `obtain ⟨hp, hq | hr⟩ := h`."
  obtain ⟨hp, hq | hr⟩ := h
  · hint "You know `p` and `q` here. Which side can you prove?"
    hint (hidden := true) "Try `left`, then `constructor`."
    left
    constructor
    · exact hp
    · exact hq
  · hint "You know `p` and `r` here. Which side can you prove?"
    hint (hidden := true) "Try `right`, then `constructor`."
    right
    constructor
    · exact hp
    · exact hr

/-!
# Conclusion

The proof followed the statement's shape. The implication gave `intro`, the hypothesis
`obtain`, the goal `left`, `right` and `constructor`. Reading shapes finds most proofs in this
world.

# On paper

Suppose $p \wedge (q \vee r)$. Then $p$ holds, and $q \vee r$ holds, so we argue by cases. If $q$, then $p \wedge q$ holds, so the left disjunct of $(p \wedge q) \vee (p \wedge r)$ is true. If $r$, then $p \wedge r$ holds, so the right disjunct is true. In both cases $(p \wedge q) \vee (p \wedge r)$, which proves the implication.
-/
