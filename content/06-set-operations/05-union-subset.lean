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
id: set-operations.union-subset
title: Proof by cases
new_theorems: Set.union_subset
disabled_theorems: Set.union_subset
disabled_tactics: simp
---

# Intro

If two sets both lie inside `C`, so does their union.

*Using* a hypothesis `h : x ∈ S ∪ T` means a proof by cases: either `x ∈ S` or `x ∈ T`, and you
must handle both. Since membership of a union is an `∨`, you can split it with `rcases` or
`obtain` as in Chapter 1.
-/

/-- If $A \subseteq C$ and $B \subseteq C$, then $A \cup B \subseteq C$. -/
theorem setops_union_subset {α : Type} (A B C : Set α) (hA : A ⊆ C) (hB : B ⊆ C) :
    A ∪ B ⊆ C := by
  hint "What does `⊆` ask you to do?"
  hint (hidden := true) "Take an element of `A ∪ B`: `intro x hx`."
  intro x hx
  hint "What do you know about `x`? Can you split it into cases?"
  hint (hidden := true) "`hx` is an `∨`. Split it into the two cases."
  hint (hidden := true) "`rcases hx with ha | hb`."
  rcases hx with ha | hb
  · hint "Which hypothesis gets you from `A` into `C`?"
    hint (hidden := true) "`hA : A ⊆ C` can be applied to `ha`: `exact hA ha`."
    exact hA ha
  · hint "And from `B` into `C`?"
    hint (hidden := true) "`exact hB hb`."
    exact hB hb

/-!
# Conclusion

`A ∪ B` is the *smallest* set containing both `A` and `B`: any set containing both contains the
union. The library calls this `Set.union_subset`.
-/
