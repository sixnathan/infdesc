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
id: sets.subset-refl
title: Every set is a subset of itself
new_theorems: Set.Subset.refl
disabled_theorems: Set.Subset.refl
new_definitions: Set.Subset
blocked_theorems: Set.Subset.rfl subset_refl subset_rfl le_refl Preorder.le_refl
---

# Intro

**Definition.** $A$ is a *subset* of $B$, written $A \subseteq B$, if every element of $A$ is an
element of $B$:
$$\forall x,\ x \in A \Rightarrow x \in B$$
For example $\{1, 2\} \subseteq \{1, 2, 3\}$, but $\{1, 4\} \not\subseteq \{1, 2, 3\}$: $4$ is in the
first and not in the second. In Lean, `A ⊆ B` unfolds to `∀ x, x ∈ A → x ∈ B`.

**Strategy (proving a subset containment).** Take an arbitrary `x ∈ A` and prove `x ∈ B`.

```
intro y hy
```

takes an arbitrary `y` and `hy : y ∈ A`, and leaves the goal `y ∈ B`.

Type `\sub` for ⊆.
-/

/-- Every set is a subset of itself: $A \subseteq A$. -/
theorem sets_subset_refl {α : Type} (A : Set α) : A ⊆ A := by
  hint "How does the book start a subset proof?"
  hint (hidden := true) "Take an element `x` of `A`."
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "Compare the goal with your hypotheses."
  hint (hidden := true) "Try `exact hx`."
  exact hx

/-!
# Conclusion

The library calls this `Set.Subset.refl`. It is yours to use from now on.

# On paper
Let $x \in A$. Then $x \in A$. Since $x$ was arbitrary, every element of $A$ is an element of $A$, so $A \subseteq A$.
-/
