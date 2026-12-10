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
id: sets.subset-trans
title: Subsets chain together
new_theorems: Set.Subset.trans
disabled_theorems: Set.Subset.trans
blocked_theorems: subset_trans Preorder.le_trans ge_trans le_trans' ge_trans' le_imp_le_of_le_of_le
---

# Intro

A hypothesis `hAB : A ⊆ B` is a function in disguise: give it a proof `hx : x ∈ A` and it
returns a proof `hAB hx : x ∈ B`. This is just modus ponens for the hidden implication.

Use that to show that being a subset is *transitive*.
-/

/-- If $A \subseteq B$ and $B \subseteq C$, then $A \subseteq C$. -/
theorem sets_subset_trans {α : Type} (A B C : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  hint "How do you start proving a subset statement?"
  hint (hidden := true) "Take an element: `intro x hx`."
  intro x hx
  hint "You have `x ∈ A` and want `x ∈ C`. Which hypotheses lead from `A` to `C`?"
  hint (hidden := true) "From `hx : x ∈ A` the hypothesis `hAB` gives `x ∈ B`, and then `hBC` gives
    `x ∈ C`. You can do this in one step by feeding the proofs into each other."
  hint (hidden := true) "Try `exact hBC (hAB hx)`. (Or `apply hBC` followed by `apply hAB`.)"
  exact hBC (hAB hx)

/-!
# Conclusion

`hBC (hAB hx)` chains two implications. The library calls this fact `Set.Subset.trans`: given
`hAB : A ⊆ B` and `hBC : B ⊆ C`, the term `Set.Subset.trans hAB hBC` proves `A ⊆ C`.
-/
