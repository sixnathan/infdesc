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
id: alternating-sums.distributive
title: Distributing intersection over union
new_theorems: Finset.mem_union Finset.mem_inter
blocked_theorems: Finset.union_inter_distrib_right Finset.inter_union_distrib_right
---

# Intro

**Distributivity.** Three sets need one more identity:
$$(A \cup B) \cap C = (A \cap C) \cup (B \cap C).$$
Two lemmas turn membership into logic:

```
Finset.mem_union : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t
Finset.mem_inter : a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t
```
-/

/-- $(A \cup B) \cap C = (A \cap C) \cup (B \cap C)$. -/
theorem alternating_sums_distributive (A B C : Finset ℕ) : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
  hint "Two finsets are equal when they have the same elements."
  hint (hidden := true) "Try `ext x`."
  ext x
  hint "Translate membership into logic."
  hint (hidden := true) "`Finset.mem_union` and `Finset.mem_inter` translate, with `simp only`."
  hint (hidden := true) "Try `simp only [Finset.mem_union, Finset.mem_inter]`."
  simp only [Finset.mem_union, Finset.mem_inter]
  hint "Now it's a propositional tautology."
  hint (hidden := true) "Try `tauto`."
  tauto

/-!
# Conclusion

Mathlib calls this `Finset.union_inter_distrib_right`. The elementwise proof shows where it comes
from: $\wedge$ distributes over $\vee$.

# On paper
We show the two sets have the same elements. For any $x$, $x \in (A \cup B) \cap C$ means $(x \in A \vee x \in B) \wedge x \in C$. Since $\wedge$ distributes over $\vee$, this is equivalent to $(x \in A \wedge x \in C) \vee (x \in B \wedge x \in C)$, which means $x \in (A \cap C) \cup (B \cap C)$. By extensionality the two sets are equal.
-/
