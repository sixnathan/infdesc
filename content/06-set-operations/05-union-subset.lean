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
goal_form: intro hA hB
---

# Intro

From `x ∈ S ∪ T`, handle two cases: `x ∈ S`, then
`x ∈ T`. Membership of a union is an `∨`, so it splits as in Chapter 1:

```
rcases hy with hS | hT
```
-/

/-- If $A \subseteq C$ and $B \subseteq C$, then $A \cup B \subseteq C$. -/
theorem setops_union_subset {α : Type} (A B C : Set α) :
    A ⊆ C → B ⊆ C → A ∪ B ⊆ C := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hA hB`."
  intro hA hB
  hint "What does `⊆` ask you to do?"
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "`hx` is an `∨`. How do you use one?"
  hint (hidden := true) "Split `hx` into its two cases."
  hint (hidden := true) "Try `rcases hx with ha | hb`."
  rcases hx with ha | hb
  · hint "Which hypothesis gets you from `A` into `C`?"
    hint (hidden := true) "Try `exact hA ha`."
    exact hA ha
  · hint "And from `B` into `C`?"
    hint (hidden := true) "Try `exact hB hb`."
    exact hB hb

/-!
# Conclusion

`A ∪ B` is the *smallest* set containing `A` and `B`. The library calls this
`Set.union_subset`.

# On paper
Suppose $A \subseteq C$ and $B \subseteq C$, and let $x \in A \cup B$. Then $x \in A$ or $x \in B$, and we consider the two cases. If $x \in A$, then $x \in C$ since $A \subseteq C$. If $x \in B$, then $x \in C$ since $B \subseteq C$. In either case $x \in C$, so $A \cup B \subseteq C$.
-/
