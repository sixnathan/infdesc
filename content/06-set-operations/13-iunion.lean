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
id: set-operations.iunion
title: Indexed unions
new_theorems: Set.mem_iUnion
new_definitions: Set.iUnion
disabled_tactics: simp
---

# Intro

A *family* of sets is a set `A i` for each index `i` in an index type `I`; in Lean it's a function
`A : I → Set α`. Its union `⋃ i, A i` (type `\U` or `\bigcup`) contains the elements that lie in
**some** `A i`:

    Set.mem_iUnion : x ∈ ⋃ i, A i ↔ ∃ i, x ∈ A i

So an indexed union is an existential quantifier.
-/

/-- Each set of a family is contained in its union: $A_i \subseteq \bigcup_{j \in I} A_j$. -/
theorem setops_subset_iUnion {α I : Type} (A : I → Set α) (i : I) : A i ⊆ ⋃ j, A j := by
  hint "What does `⊆` ask you to do?"
  hint (hidden := true) "Take an element of `A i`: `intro x hx`."
  intro x hx
  hint "What does membership of `⋃ j, A j` mean?"
  hint (hidden := true) "Rewrite with `Set.mem_iUnion` to see the `∃`."
  hint (hidden := true) "`rw [Set.mem_iUnion]`."
  rw [Set.mem_iUnion]
  hint "What does an `∃` goal ask you to provide?"
  hint (hidden := true) "Which index do you know `x` lies in?"
  hint (hidden := true) "`use i`."
  use i

/-!
# Conclusion

`use i` supplied the index and Lean closed `x ∈ A i` with `hx` automatically.
-/
