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
id: set-operations.inter-subset
title: Intersections are smaller
new_theorems: Set.inter_subset_left Set.inter_subset_right
disabled_theorems: Set.inter_subset_left Set.inter_subset_right
disabled_tactics: simp
---

# Intro

Everything in `A ∩ B` is in `A`.
-/

/-- $A \cap B \subseteq A$. -/
theorem setops_inter_subset_left {α : Type} (A B : Set α) : A ∩ B ⊆ A := by
  hint "What does `⊆` ask you to do?"
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "`hx : x ∈ A ∩ B` is a conjunction. How do you use one?"
  hint (hidden := true) "Split `hx` in two. No rewrite needed."
  hint (hidden := true) "Try `obtain ⟨ha, hb⟩ := hx`."
  obtain ⟨ha, hb⟩ := hx
  hint "Is the goal among your hypotheses?"
  hint (hidden := true) "Try `exact ha`."
  exact ha

/-!
# Conclusion

The library has this as `Set.inter_subset_left`, and `Set.inter_subset_right : A ∩ B ⊆ B`.

# On paper
Let $x \in A \cap B$. By definition of intersection, $x \in A$ and $x \in B$; in particular $x \in A$. Hence $A \cap B \subseteq A$.
-/
