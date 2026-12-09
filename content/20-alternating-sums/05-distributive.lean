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

To handle three sets we need a set identity: intersecting with $C$ distributes over a union,
$$(A \cup B) \cap C = (A \cap C) \cup (B \cap C).$$

Prove it the usual way, by showing both sides have the same elements:

1. `ext x` reduces the goal to `x ∈ (A ∪ B) ∩ C ↔ x ∈ A ∩ C ∪ B ∩ C`.
2. `simp only [Finset.mem_union, Finset.mem_inter]` unfolds membership into `∨` and `∧`.
3. What is left is pure propositional logic, which `tauto` handles.
-/

/-- $(A \cup B) \cap C = (A \cap C) \cup (B \cap C)$. -/
theorem alternating_sums_distributive (A B C : Finset ℕ) : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
  hint "Two finsets are equal when they have the same elements. Start with `ext x`."
  ext x
  hint "Translate membership into logic with `simp only [Finset.mem_union, Finset.mem_inter]`."
  simp only [Finset.mem_union, Finset.mem_inter]
  hint "Now it's a propositional tautology."
  tauto

/-!
# Conclusion

Mathlib calls this `Finset.union_inter_distrib_right`, but the elementwise proof shows where it
comes from: $\wedge$ distributes over $\vee$.
-/
