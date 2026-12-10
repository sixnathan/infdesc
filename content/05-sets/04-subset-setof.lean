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
id: sets.subset-setof
title: Weakening the condition
blocked_theorems: Set.sep_subset
---

# Intro

Sets defined by properties are compared by comparing the properties. If every element of the
first set satisfies `P x ∧ Q x`, it certainly satisfies `P x`.

You can rewrite in a hypothesis `h` and the goal at the same time:
`rw [Set.mem_ofPred_eq] at h ⊢` (type `⊢` as `\|-`).
-/

/-- $\{x \mid P(x) \wedge Q(x)\} \subseteq \{x \mid P(x)\}$. -/
theorem sets_subset_setOf {α : Type} (P Q : α → Prop) : {x | P x ∧ Q x} ⊆ {x | P x} := by
  hint "How do you start a subset proof?"
  hint (hidden := true) "As always for a subset, start with `intro x hx`."
  intro x hx
  hint "What do the set-builder memberships in `hx` and in the goal mean?"
  hint (hidden := true) "Unfold both with `Set.mem_ofPred_eq`, in one `rw`."
  hint (hidden := true) "Type `rw [Set.mem_ofPred_eq] at hx ⊢`."
  rw [Set.mem_ofPred_eq] at hx ⊢
  hint "`hx` is a conjunction. Which part of it do you need?"
  hint (hidden := true) "Take it apart with `obtain ⟨hP, hQ⟩ := hx`."
  obtain ⟨hP, hQ⟩ := hx
  hint "The goal is now one of your hypotheses."
  hint (hidden := true) "`exact hP`."
  exact hP

/-!
# Conclusion

Subset proofs about set-builder sets reduce to plain logic about the defining properties.
-/
