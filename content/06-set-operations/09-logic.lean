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
id: set-operations.logic
title: Set identities are tautologies
blocked_theorems: Set.inter_union_distrib_left
---

# Intro

After `ext`, the memberships `x ∈ A`, `x ∈ B`, `x ∈ C` behave like propositions `p`, `q`, `r`,
and a set identity built from `∩`, `∪`, `\` and `ᶜ` becomes a tautology in disguise.
-/

/-- $A \cap (B \cup C) = (A \cap B) \cup (A \cap C)$. -/
theorem setops_inter_union_distrib {α : Type} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Try `ext x`."
  ext x
  hint "Unfold all the memberships at once."
  hint (hidden := true) "List the needed membership lemmas for `simp only`."
  hint (hidden := true) "Try `simp only [Set.mem_inter_iff, Set.mem_union]`."
  simp only [Set.mem_inter_iff, Set.mem_union]
  hint "Look at what's left. Is it pure logic?"
  hint (hidden := true) "It's `p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r)`."
  hint (hidden := true) "Try `tauto`."
  tauto

/-!
# Conclusion

`∩`, `∪`, `ᶜ` mirror `∧`, `∨`, `¬`, and `⊆`, `=` mirror `→`, `↔`. That is the book's
comparison of set operations with logical operators.

# On paper
Let $x$ be arbitrary, and write $p$, $q$, $r$ for $x \in A$, $x \in B$, $x \in C$. Then $x \in A \cap (B \cup C)$ means $p \wedge (q \vee r)$, and $x \in (A \cap B) \cup (A \cap C)$ means $(p \wedge q) \vee (p \wedge r)$. These are logically equivalent by the distributive law of $\wedge$ over $\vee$, which a truth table confirms. So the two sets have the same elements, and are equal by extensionality.
-/
