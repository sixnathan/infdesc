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
id: set-operations.boss
title: "Distributing over a family"
disabled_tactics: simp
blocked_theorems: Set.inter_iUnion
---

# Intro

Intersecting a set with a family's union gives the union of the intersections. `tauto` can't
help: `⋃` hides a quantifier.
-/

/-- $B \cap \bigcup_i A_i = \bigcup_i (B \cap A_i)$. -/
theorem setops_distributing_over_family {α I : Type} (A : I → Set α) (B : Set α) :
    B ∩ (⋃ i, A i) = ⋃ i, (B ∩ A i) := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Try `ext x`, then `constructor`."
  ext x
  constructor
  · hint "Assume the left side and unfold what it says."
    hint (hidden := true) "Rewrite `hx` with `Set.mem_inter_iff` and `Set.mem_iUnion`, then split it."
    hint (hidden := true) "Try `intro hx`, `rw [Set.mem_inter_iff, Set.mem_iUnion] at hx`, then `obtain ⟨hb, i, hi⟩ := hx`."
    intro hx
    rw [Set.mem_inter_iff, Set.mem_iUnion] at hx
    obtain ⟨hb, i, hi⟩ := hx
    hint "The goal is a union. What does it ask for?"
    hint (hidden := true) "Unfold it and give an index."
    hint (hidden := true) "Try `rw [Set.mem_iUnion]`, then `use i`."
    rw [Set.mem_iUnion]
    use i
    hint "Do you have both halves?"
    hint (hidden := true) "Try `exact ⟨hb, hi⟩`."
    exact ⟨hb, hi⟩
  · hint "Now assume the right side. What does it give you?"
    hint (hidden := true) "Unfold, take out an index, split the intersection."
    hint (hidden := true) "Try `intro hx`, `rw [Set.mem_iUnion] at hx`, `obtain ⟨i, hb, hi⟩ := hx`, then `rw [Set.mem_inter_iff, Set.mem_iUnion]`."
    intro hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨i, hb, hi⟩ := hx
    rw [Set.mem_inter_iff, Set.mem_iUnion]
    hint "The goal pairs a membership with an `∃`. Build it in one go?"
    hint (hidden := true) "Try `exact ⟨hb, i, hi⟩`."
    exact ⟨hb, i, hi⟩

/-!
# Conclusion

The distributive law for a family: `∩` distributes over `⋃` as `∧` distributes over `∃`.

# On paper
We prove double containment. ($\subseteq$) Let $x \in B \cap \bigcup_i A_i$. Then $x \in B$, and $x \in A_i$ for some index $i$. For that $i$, $x \in B \cap A_i$, so $x \in \bigcup_i (B \cap A_i)$. ($\supseteq$) Let $x \in \bigcup_i (B \cap A_i)$. Then for some index $i$, $x \in B$ and $x \in A_i$. The latter gives $x \in \bigcup_i A_i$, so $x \in B \cap \bigcup_i A_i$. Hence the two sets are equal.
-/
