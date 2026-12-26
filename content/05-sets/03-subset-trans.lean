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
disabled_tactics: tauto
goal_form: intro hAB hBC
---

# Intro

A hypothesis `hAB : A ⊆ B` is a function: given `hx : x ∈ A`, it returns `hAB hx : x ∈ B`.
This is modus ponens for the hidden implication. Use it to show that `⊆` is *transitive*.
-/

/-- If $A \subseteq B$ and $B \subseteq C$, then $A \subseteq C$. -/
theorem sets_subset_trans {α : Type} (A B C : Set α) :
    A ⊆ B → B ⊆ C → A ⊆ C := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hAB hBC`."
  intro hAB hBC
  hint "How do you start a subset proof?"
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "Which hypotheses lead from `A` to `C`?"
  hint (hidden := true) "`hAB hx : x ∈ B`. Feed that to `hBC`."
  hint (hidden := true) "Try `exact hBC (hAB hx)`."
  exact hBC (hAB hx)

/-!
# Conclusion

The library calls this `Set.Subset.trans`: `Set.Subset.trans hAB hBC` proves `A ⊆ C`.

# On paper
Suppose $A \subseteq B$ and $B \subseteq C$, and let $x \in A$. Since $A \subseteq B$, we have $x \in B$; since $B \subseteq C$, we have $x \in C$. As $x \in A$ was arbitrary, $A \subseteq C$.
-/
