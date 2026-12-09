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
title: "Boss: distributing over a family"
disabled_tactics: simp
blocked_theorems: Set.inter_iUnion
---

# Intro

Time to put it all together. Intersecting a set with a union of a family is the same as taking
the union of the intersections. `tauto` won't help here because there's a quantifier hiding in
`⋃`.

You may find `rintro` with nested patterns handy, e.g. `rintro ⟨hb, i, hi⟩`, and remember that
membership in `∩` and `⋃` can be taken apart directly with `obtain`.
-/

/-- $B \cap \bigcup_i A_i = \bigcup_i (B \cap A_i)$. -/
theorem setops_boss {α I : Type} (A : I → Set α) (B : Set α) :
    B ∩ (⋃ i, A i) = ⋃ i, (B ∩ A i) := by
  hint "Compare elements with `ext x`, then prove both directions."
  ext x
  constructor
  · hint "Assume `x ∈ B ∩ ⋃ i, A i`. Split it: `intro hx`, then
      `rw [Set.mem_inter_iff, Set.mem_iUnion] at hx`."
    intro hx
    rw [Set.mem_inter_iff, Set.mem_iUnion] at hx
    obtain ⟨hb, i, hi⟩ := hx
    hint "The goal is a union, so give an index: `rw [Set.mem_iUnion]` and `use i`."
    rw [Set.mem_iUnion]
    use i
    hint (hidden := true) "`exact ⟨hb, hi⟩`."
    exact ⟨hb, hi⟩
  · hint "Now assume `x ∈ ⋃ i, B ∩ A i`. Unfold with `rw [Set.mem_iUnion]`, take out an index
      `i`, and split `x ∈ B ∩ A i`."
    intro hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨i, hb, hi⟩ := hx
    rw [Set.mem_inter_iff, Set.mem_iUnion]
    hint (hidden := true) "`exact ⟨hb, i, hi⟩`."
    exact ⟨hb, i, hi⟩

/-!
# Conclusion

Excellent! This is the indexed version of the distributive law. You now speak the language of
sets; next you'll study functions between them.
-/
