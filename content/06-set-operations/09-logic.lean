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

Did you notice? Every proof in this world went: `ext x`, unfold the memberships, then pure logic.
After unfolding, `x ∈ A`, `x ∈ B`, `x ∈ C` behave like propositional variables `p`, `q`, `r`, and
the set identity becomes a tautology, which `tauto` can prove.

So here is a fast route for any identity built from `∩`, `∪`, `\` and `ᶜ`:

    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
    tauto

The statement below is the distributive law. (Of course, you may also prove it by hand!)
-/

/-- $A \cap (B \cup C) = (A \cap B) \cup (A \cap C)$. -/
theorem setops_inter_union_distrib {α : Type} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "`ext x`."
  ext x
  hint "Unfold all the memberships at once."
  hint (hidden := true) "Which membership lemmas does the goal need? `simp only [...]` takes them
    all."
  hint (hidden := true) "`simp only [Set.mem_inter_iff, Set.mem_union]`."
  simp only [Set.mem_inter_iff, Set.mem_union]
  hint "Look at the shape of what's left. Is it pure logic?"
  hint (hidden := true) "It's `p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r)`, a tautology."
  hint (hidden := true) "`tauto`."
  tauto

/-!
# Conclusion

This is what the book means by comparing set operations with logical operators: `∩`, `∪`, `ᶜ`
mirror `∧`, `∨`, `¬`, and `⊆`, `=` mirror `→`, `↔`.
-/
