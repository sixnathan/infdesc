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

Not every fact about sets is a bare tautology: here a *hypothesis* `A ⊆ B` matters. The
statement says that `A ⊆ B` exactly when `A ∪ B = B`.
-/

/-- $A \subseteq B$ if and only if $A \cup B = B$. -/
theorem setops_union_eq_right {α : Type} (A B : Set α) : A ⊆ B ↔ A ∪ B = B := by
  hint "How many directions does an `↔` have?"
  hint (hidden := true) "`constructor`."
  constructor
  · hint "Assume `A ⊆ B`. How did you prove two sets equal using `⊆`?"
    hint (hidden := true) "`intro h`, then split the equality into two inclusions."
    hint (hidden := true) "`intro h` then `apply Set.Subset.antisymm`."
    intro h
    apply Set.Subset.antisymm
    · hint "Think about elements. Where can an element of `A ∪ B` come from?"
      hint (hidden := true) "Take `x ∈ A ∪ B` and split into cases."
      hint (hidden := true) "`intro x hx`, `rcases hx with ha | hb`, then `exact h ha` and
        `exact hb`."
      intro x hx
      rcases hx with ha | hb
      · exact h ha
      · exact hb
    · hint "Have you seen this inclusion before?"
      hint (hidden := true) "This is `Set.subset_union_right`."
      exact Set.subset_union_right
  · hint "Assume `A ∪ B = B` and take an element of `A`."
    hint (hidden := true) "`intro h x hx`."
    intro h x hx
    hint "Here `h : A ∪ B = B`. Where else does `x` live, and how can `h` help?"
    hint (hidden := true) "Since `x ∈ A`, `x ∈ A ∪ B`; then rewrite with `h`."
    hint (hidden := true) "Try `have hx' : x ∈ A ∪ B := Set.subset_union_left hx`."
    have hx' : x ∈ A ∪ B := Set.subset_union_left hx
    hint (hidden := true) "`rw [h] at hx'` then `exact hx'`."
    rw [h] at hx'
    exact hx'

/-!
# Conclusion

Likewise `A ⊆ B ↔ A ∩ B = A`. Statements like these turn subset questions into equations.
-/
