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
id: set-operations.inter-comm
title: Intersection is commutative
new_theorems: Set.inter_comm
disabled_theorems: Set.inter_comm
disabled_tactics: simp tauto
---

# Intro

Intersection ignores the order of the sets. A shortcut from Chapter 1:

```
rintro ⟨h₁, h₂⟩
```

introduces a conjunction and splits it in one go.
-/

/-- $A \cap B = B \cap A$. -/
theorem setops_inter_comm {α : Type} (A B : Set α) : A ∩ B = B ∩ A := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Try `ext x`."
  ext x
  hint "Can you unfold the two memberships?"
  hint (hidden := true) "Rewrite both sides with `Set.mem_inter_iff`."
  hint (hidden := true) "Try `rw [Set.mem_inter_iff, Set.mem_inter_iff]`."
  rw [Set.mem_inter_iff, Set.mem_inter_iff]
  hint "An `↔`. How many directions?"
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Take the hypothesis apart, then rebuild it the other way round."
    hint (hidden := true) "`rintro` introduces and splits in one go."
    hint (hidden := true) "Try `rintro ⟨ha, hb⟩`, then `exact ⟨hb, ha⟩`."
    rintro ⟨ha, hb⟩
    exact ⟨hb, ha⟩
  · hint "Just like the first direction."
    hint (hidden := true) "Try `rintro ⟨hb, ha⟩`, then `exact ⟨ha, hb⟩`."
    rintro ⟨hb, ha⟩
    exact ⟨ha, hb⟩

/-!
# Conclusion

`A ∩ B = B ∩ A` because `p ∧ q ↔ q ∧ p`. The library calls it `Set.inter_comm`.

# On paper
We prove double containment. Let $x \in A \cap B$. Then $x \in A$ and $x \in B$, that is, $x \in B$ and $x \in A$, so $x \in B \cap A$. This shows $A \cap B \subseteq B \cap A$; the reverse containment is the same argument with $A$ and $B$ swapped. Hence $A \cap B = B \cap A$.
-/
