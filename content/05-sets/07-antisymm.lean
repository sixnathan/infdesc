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
id: sets.antisymm
title: Double containment
new_theorems: Set.Subset.antisymm
goal_form: intro h1 h2 h3
---

# Intro

To prove `A = B`, prove `A ⊆ B` and `B ⊆ A`.

The library's `Set.Subset.antisymm` turns those two containments into the equality, so
applying it leaves exactly those two goals.
-/

/-- If $A \subseteq B$, $B \subseteq C$ and $C \subseteq A$, then $A = B$. -/
theorem sets_antisymm {α : Type} (A B C : Set α) :
    A ⊆ B → B ⊆ C → C ⊆ A → A = B := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h1 h2 h3`."
  intro h1 h2 h3
  hint "How can you split a set equality into two easier goals?"
  hint (hidden := true) "Try `apply Set.Subset.antisymm`."
  apply Set.Subset.antisymm
  · hint "This containment is one of your hypotheses."
    hint (hidden := true) "Try `exact h1`."
    exact h1
  · hint "Which hypotheses lead from `B` back to `A`?"
    hint (hidden := true) "Go the long way round: `B` to `C` to `A`."
    hint (hidden := true) "Try `exact Set.Subset.trans h2 h3`."
    exact Set.Subset.trans h2 h3

/-!
# Conclusion

Double containment trades one equation for two containments, each proved element by element.

# On paper
We prove $A = B$ by double containment. ($\subseteq$) This is the hypothesis $A \subseteq B$. ($\supseteq$) Since $B \subseteq C$ and $C \subseteq A$, transitivity of $\subseteq$ gives $B \subseteq A$. Hence $A = B$.
-/
