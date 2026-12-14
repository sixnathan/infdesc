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
id: set-operations.iinter
title: Indexed intersections
new_theorems: Set.mem_iInter
new_definitions: Set.iInter
disabled_tactics: simp
---

# Intro

The intersection `⋂ i, A i` holds the elements in every `A i`:

```
Set.mem_iInter : x ∈ ⋂ i, A i ↔ ∀ i, x ∈ A i
```

This level *uses* each kind: membership of a union, then of an intersection.

Type `\I` or `\bigcap` for ⋂.
-/

/-- If $A_i \subseteq B$ for every $i$, then $\bigcup_i A_i \subseteq B$, and $\bigcap_i A_i \subseteq A_j$ for each $j$. -/
theorem setops_iUnion_iInter {α I : Type} (A : I → Set α) (B : Set α) (h : ∀ i, A i ⊆ B)
    (j : I) : (⋃ i, A i) ⊆ B ∧ (⋂ i, A i) ⊆ A j := by
  hint "How many claims are there?"
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Take an element of the union. What does its membership mean?"
    hint (hidden := true) "Introduce `x` and `hx`, then unfold `hx` with `Set.mem_iUnion`."
    hint (hidden := true) "Try `intro x hx`, then `rw [Set.mem_iUnion] at hx`."
    intro x hx
    rw [Set.mem_iUnion] at hx
    hint "`hx` is an existential. How do you use one?"
    hint (hidden := true) "Try `obtain ⟨i, hi⟩ := hx`."
    obtain ⟨i, hi⟩ := hx
    hint "Which hypothesis gets you from `A i` into `B`?"
    hint (hidden := true) "Try `exact h i hi`."
    exact h i hi
  · hint "Take an element of the intersection. What does its membership mean?"
    hint (hidden := true) "Try `intro x hx`, then `rw [Set.mem_iInter] at hx`."
    intro x hx
    rw [Set.mem_iInter] at hx
    hint "`hx` is a `∀`. How do you use one?"
    hint (hidden := true) "Try `exact hx j`."
    exact hx j

/-!
# Conclusion

Using a union means taking out an index (`obtain`). Using an intersection means specialising
to one (`hx j`).

# On paper
For the first part, let $x \in \bigcup_i A_i$. Then $x \in A_i$ for some index $i$. By hypothesis $A_i \subseteq B$, so $x \in B$. Hence $\bigcup_i A_i \subseteq B$.

For the second part, let $x \in \bigcap_i A_i$. Then $x \in A_i$ for every index $i$, and in particular for $i = j$. So $x \in A_j$, and hence $\bigcap_i A_i \subseteq A_j$.
-/
