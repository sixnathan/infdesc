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
id: set-operations.union-eq
title: Subsets via unions
new_theorems: Set.union_eq_right
disabled_theorems: Set.union_eq_right
disabled_tactics: simp
---

# Intro

Not every fact about sets is a bare tautology: here a *hypothesis* `A ⊆ B` matters. Prove that
`A ⊆ B` exactly when `A ∪ B = B`. You'll have to think about elements in each direction.
-/

/-- $A \subseteq B$ if and only if $A \cup B = B$. -/
theorem setops_union_eq_right {α : Type} (A B : Set α) : A ⊆ B ↔ A ∪ B = B := by
  hint "Two directions: `constructor`."
  constructor
  · intro h
    hint "To prove `A ∪ B = B`, use `apply Set.Subset.antisymm`."
    apply Set.Subset.antisymm
    · hint "Take `x ∈ A ∪ B` and split into cases."
      intro x hx
      rcases hx with ha | hb
      · exact h ha
      · exact hb
    · hint "This is `Set.subset_union_right`."
      exact Set.subset_union_right
  · intro h x hx
    hint "Here `h : A ∪ B = B`. Since `x ∈ A`, `x ∈ A ∪ B`; then rewrite with `h`.
      Try `have hx' : x ∈ A ∪ B := Set.subset_union_left hx`."
    have hx' : x ∈ A ∪ B := Set.subset_union_left hx
    hint (hidden := true) "`rw [h] at hx'` then `exact hx'`."
    rw [h] at hx'
    exact hx'

/-!
# Conclusion

Likewise `A ⊆ B ↔ A ∩ B = A`. Statements like these turn subset questions into equations.
-/
