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
---

# Intro

The book's favourite way to prove `A = B` is *double containment*: prove `A ⊆ B` and `B ⊆ A`.
The library packages this as

    Set.Subset.antisymm : A ⊆ B → B ⊆ A → A = B

so `apply Set.Subset.antisymm` replaces a goal `A = B` by the two goals `A ⊆ B` and `B ⊆ A`.

Here three sets sit in a circle of containments. Show the first two are equal.
-/

/-- If $A \subseteq B$, $B \subseteq C$ and $C \subseteq A$, then $A = B$. -/
theorem sets_antisymm {α : Type} (A B C : Set α) (h1 : A ⊆ B) (h2 : B ⊆ C) (h3 : C ⊆ A) :
    A = B := by
  hint "How can you split an equality of sets into two easier goals?"
  hint (hidden := true) "Prove the equality by double containment: `apply Set.Subset.antisymm`."
  apply Set.Subset.antisymm
  · hint "This containment is one of your hypotheses."
    hint (hidden := true) "`exact h1`."
    exact h1
  · hint "Which hypotheses lead from `B` back to `A`?"
    hint (hidden := true) "Go the long way round the circle: from `B` to `C` to `A`."
    hint (hidden := true) "`exact Set.Subset.trans h2 h3` works. So does `intro x hx` followed by
      `exact h3 (h2 hx)`."
    exact Set.Subset.trans h2 h3

/-!
# Conclusion

Double containment splits one hard goal into two easier ones, each proved by "take an element".
-/
