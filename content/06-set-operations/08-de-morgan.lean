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
id: set-operations.de-morgan
title: De Morgan's law
new_theorems: Set.compl_union
disabled_theorems: Set.compl_union
disabled_tactics: simp tauto
---

# Intro

De Morgan's laws in logic say `¬(p ∨ q) ↔ ¬p ∧ ¬q` and `¬(p ∧ q) ↔ ¬p ∨ ¬q`. Each gives a law
for sets. Prove the first one by hand: it's good practice with `∨`, `∧` and `¬` all at once.
-/

/-- De Morgan: $(A \cup B)^c = A^c \cap B^c$. -/
theorem setops_compl_union {α : Type} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  hint "Start with `ext x`."
  ext x
  hint "Unfold everything: `rw [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_compl_iff,
    Set.mem_compl_iff, Set.mem_union]`."
  rw [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_compl_iff, Set.mem_union]
  constructor
  · hint "Assume `h : ¬(x ∈ A ∨ x ∈ B)`. For `x ∉ A`, assume `x ∈ A` and contradict `h`."
    intro h
    constructor
    · intro ha
      hint (hidden := true) "`left` would prove `x ∈ A ∨ x ∈ B` from `ha`. So: `exact h (Or.inl ha)`,
        or `apply h` then `left` then `exact ha`."
      apply h
      left
      exact ha
    · intro hb
      apply h
      right
      exact hb
  · hint "Assume both `x ∉ A` and `x ∉ B` (`rintro ⟨hna, hnb⟩`), then assume `x ∈ A ∨ x ∈ B`
      and split into cases."
    rintro ⟨hna, hnb⟩ h
    rcases h with ha | hb
    · exact hna ha
    · exact hnb hb

/-!
# Conclusion

The library has `Set.compl_union`, and the other law as `Set.compl_inter : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ`.
-/
