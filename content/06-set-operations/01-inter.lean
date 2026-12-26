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
id: set-operations.inter
title: Intersection
new_theorems: Set.mem_inter_iff
new_definitions: Set.inter
disabled_tactics: simp tauto
blocked_theorems: Set.mem_inter
goal_form: intro ha hb
---

# Intro

**Definition.** The *intersection* $A \cap B$ is the set of objects in both $A$ and $B$:
$x \in A \cap B \iff x \in A \wedge x \in B$. For example $\{1, 2, 3\} \cap \{2, 3, 4\} = \{2, 3\}$,
and $\{1\} \cap \{2\} = \varnothing$. In Lean:

```
Set.mem_inter_iff x A B : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B
```

Type `\cap` or `\inter` for ∩.
-/

/-- If $x \in A$ and $x \in B$, then $x \in A \cap B$. -/
theorem setops_mem_inter {α : Type} (A B : Set α) (x : α) :
    x ∈ A → x ∈ B → x ∈ A ∩ B := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro ha hb`."
  intro ha hb
  hint "What does `x ∈ A ∩ B` mean? Which theorem says?"
  hint (hidden := true) "Rewrite the goal with `Set.mem_inter_iff`."
  hint (hidden := true) "Try `rw [Set.mem_inter_iff]`."
  rw [Set.mem_inter_iff]
  hint "A conjunction. Do you have both pieces?"
  hint (hidden := true) "`ha` and `hb` are the two halves."
  hint (hidden := true) "Try `exact ⟨ha, hb⟩`."
  exact ⟨ha, hb⟩

/-!
# Conclusion

`x ∈ A ∩ B` is *by definition* `x ∈ A ∧ x ∈ B`, so `obtain` and `⟨ha, hb⟩` work without
rewriting first.

# On paper
Since $x \in A$ and $x \in B$, the definition of intersection gives $x \in A \cap B$.
-/
