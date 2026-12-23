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
id: set-operations.union
title: Union
new_theorems: Set.mem_union Set.subset_union_left Set.subset_union_right
disabled_theorems: Set.subset_union_left Set.subset_union_right
new_definitions: Set.union
disabled_tactics: simp tauto
blocked_theorems: Set.subset_union_of_subset_left
---

# Intro

**Definition.** The *union* $A \cup B$ is the set of objects in $A$ or in $B$, or in both:
$x \in A \cup B \iff x \in A \vee x \in B$. For example $\{1, 2\} \cup \{2, 3\} = \{1, 2, 3\}$.
In Lean:

```
Set.mem_union x A B : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B
```

Type `\cup` or `\union` for ∪.
-/

/-- $A \subseteq A \cup B$. -/
theorem setops_subset_union_left {α : Type} (A B : Set α) : A ⊆ A ∪ B := by
  hint "What does `⊆` ask you to do?"
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "What does `x ∈ A ∪ B` mean?"
  hint (hidden := true) "Rewrite the goal with `Set.mem_union` to see the `∨`."
  hint (hidden := true) "Try `rw [Set.mem_union]`."
  rw [Set.mem_union]
  hint "Which side of the `∨` do you know?"
  hint (hidden := true) "You know `x ∈ A`, the left side."
  hint (hidden := true) "Try `left`, then `exact hx`."
  left
  exact hx

/-!
# Conclusion

Likewise `B ⊆ A ∪ B`. The library has both: `Set.subset_union_left` and
`Set.subset_union_right`.

# On paper
Let $x \in A$. Then the statement "$x \in A$ or $x \in B$" is true, since its first part is, so $x \in A \cup B$. Hence $A \subseteq A \cup B$.
-/
