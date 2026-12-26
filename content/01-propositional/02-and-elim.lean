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
id: propositional.and-elim
title: Using "and"
new_tactics: obtain
goal_form: intro h
---

# Intro

From $p \wedge q$ you may use $p$, and you may use $q$.

```
obtain ⟨ha, hb⟩ := hab
```

splits `hab : a ∧ b` into `ha : a` and `hb : b`. The names are yours to choose. Without
splitting, `hab.1 : a` and `hab.2 : b` name the two halves.

Type `\<` `\>` for ⟨ ⟩.
-/

/-- Conjunction is symmetric: if $p \wedge q$ then $q \wedge p$. -/
theorem propositional_and_elim (p q : Prop) :
    p ∧ q → q ∧ p := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "What does the hypothesis `h` give you?"
  hint (hidden := true) "Take `h` apart into its two halves."
  hint (hidden := true) "Try `obtain ⟨hp, hq⟩ := h`."
  obtain ⟨hp, hq⟩ := h
  hint "Now you have both halves. What is the shape of the goal?"
  hint (hidden := true) "The goal is a conjunction. Try `constructor`."
  constructor
  · hint "Which hypothesis proves `q`?"
    hint (hidden := true) "Try `exact hq`."
    exact hq
  · hint (hidden := true) "Try `exact hp`."
    exact hp

/-!
# Conclusion

Proving a conjunction and using one are mirror images. `constructor` builds a pair, and
`obtain` takes one apart.

# On paper

Suppose $p \wedge q$. Then in particular $p$ holds and $q$ holds. Having both conjuncts, in the order $q$ then $p$, we conclude $q \wedge p$.
-/
