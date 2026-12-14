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
id: sets.ext
title: Set equality
new_tactics: ext
new_theorems: Set.ext
---

# Intro

Two sets are equal when they have the same elements: the *axiom of extensionality*.

```
ext y
```

turns a goal `A = B` into `y ∈ A ↔ y ∈ B` for a fresh `y`.
-/

/-- $\{x \mid P(x) \wedge Q(x)\} = \{x \mid Q(x) \wedge P(x)\}$. -/
theorem sets_ext {α : Type} (P Q : α → Prop) : {x | P x ∧ Q x} = {x | Q x ∧ P x} := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Try `ext x`."
  ext x
  hint "What do the two memberships mean?"
  hint (hidden := true) "Try `rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]`."
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  hint "How do you prove an `↔`?"
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Assume the left side. What does it give you?"
    hint (hidden := true) "Try `intro h`, then `obtain ⟨hP, hQ⟩ := h`."
    intro h
    obtain ⟨hP, hQ⟩ := h
    hint "Build the right side from the pieces."
    hint (hidden := true) "Try `exact ⟨hQ, hP⟩`."
    exact ⟨hQ, hP⟩
  · intro h
    obtain ⟨hQ, hP⟩ := h
    exact ⟨hP, hQ⟩

/-!
# Conclusion

The theorem behind `ext` is `Set.ext`.

# On paper
By extensionality it suffices to show, for an arbitrary $x$, that $x$ is in the left-hand set if and only if it is in the right-hand set, that is, $P(x) \wedge Q(x) \Leftrightarrow Q(x) \wedge P(x)$. If $P(x) \wedge Q(x)$, then we have $Q(x)$ and $P(x)$, so $Q(x) \wedge P(x)$. The converse is the same argument with the roles of $P$ and $Q$ swapped.
-/
