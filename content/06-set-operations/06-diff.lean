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
id: set-operations.diff
title: Relative complement
new_theorems: Set.mem_sdiff
new_definitions: Set.diff
disabled_tactics: simp tauto
blocked_theorems: Set.sdiff_inter_self Set.diff_inter_self
---

# Intro

The *relative complement* `A \ B` (type `\\` or `\setminus`; read "`A` minus `B`") contains the
elements of `A` that are **not** in `B`:

    Set.mem_sdiff x : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B

Show that nothing in `A \ B` is in `B`.
-/

/-- $(A \setminus B) \cap B = \varnothing$. -/
theorem setops_diff_inter {α : Type} (A B : Set α) : (A \ B) ∩ B = ∅ := by
  hint "To show a set is empty: `rw [Set.eq_empty_iff_forall_notMem]` and take an element."
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  hint "Unfold `hx`: `rw [Set.mem_inter_iff, Set.mem_sdiff] at hx`."
  rw [Set.mem_inter_iff, Set.mem_sdiff] at hx
  hint "Now take `hx` apart. Nested brackets work: `obtain ⟨⟨ha, hnb⟩, hb⟩ := hx`."
  obtain ⟨⟨ha, hnb⟩, hb⟩ := hx
  hint (hidden := true) "`hnb : x ∉ B` and `hb : x ∈ B`. `exact hnb hb`."
  exact hnb hb

/-!
# Conclusion

`x ∉ B` is `x ∈ B → False`, so `hnb hb` is a contradiction.
-/
