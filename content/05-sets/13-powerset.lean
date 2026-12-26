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
id: sets.powerset
title: Power sets
new_theorems: Set.mem_powerset_iff
new_definitions: Set.powerset
disabled_tactics: simp tauto
blocked_theorems: Set.powerset_mono
goal_form: intro h
---

# Intro

**Definition.** The *power set* $\mathcal{P}(A)$ is the set of all subsets of $A$:
$X \in \mathcal{P}(A)$ exactly when $X \subseteq A$. Its elements are sets. For example
$\mathcal{P}(\{1, 2\}) = \{\varnothing, \{1\}, \{2\}, \{1, 2\}\}$, so $\{1\} \in \mathcal{P}(\{1, 2\})$
but $1 \notin \mathcal{P}(\{1, 2\})$. In Lean:

```
Set.mem_powerset_iff : X ∈ 𝒫 A ↔ X ⊆ A
```

Type `\powerset` for 𝒫.
-/

/-- If $A \subseteq B$ then $\mathcal{P}(A) \subseteq \mathcal{P}(B)$. -/
theorem sets_powerset_mono {α : Type} (A B : Set α) :
    A ⊆ B → 𝒫 A ⊆ 𝒫 B := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Elements of `𝒫 A` are sets. How does a subset proof start?"
  hint (hidden := true) "Try `intro X hX`."
  intro X hX
  hint "Translate both memberships into subset statements."
  hint (hidden := true) "Try `rw [Set.mem_powerset_iff] at hX ⊢`."
  rw [Set.mem_powerset_iff] at hX ⊢
  hint "You have `X ⊆ A` and `A ⊆ B`. Seen this before?"
  hint (hidden := true) "Try `exact Set.Subset.trans hX h`."
  exact Set.Subset.trans hX h

/-!
# On paper
Suppose $A \subseteq B$, and let $X \in \mathcal{P}(A)$. By definition of the power set, $X \subseteq A$. Since also $A \subseteq B$, transitivity gives $X \subseteq B$, that is, $X \in \mathcal{P}(B)$. Hence $\mathcal{P}(A) \subseteq \mathcal{P}(B)$.
-/
