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
id: set-operations.compl
title: Complements
new_theorems: Set.mem_compl_iff
new_definitions: Set.compl
disabled_tactics: simp tauto
blocked_theorems: compl_compl
---

# Intro

The *complement* `Aᶜ` (type `\^c`) contains everything (of the ambient type) that is **not** in
`A`. It is the relative complement `Set.univ \ A`.

    Set.mem_compl_iff A x : x ∈ Aᶜ ↔ x ∉ A

The statement says that taking the complement twice gets you back where you started.
-/

/-- $(A^c)^c = A$. -/
theorem setops_compl_compl {α : Type} (A : Set α) : Aᶜᶜ = A := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "`ext x`."
  ext x
  hint "Unfold both complements."
  hint (hidden := true) "`rw [Set.mem_compl_iff, Set.mem_compl_iff]`."
  rw [Set.mem_compl_iff, Set.mem_compl_iff]
  hint "Two directions."
  hint (hidden := true) "`constructor`."
  constructor
  · hint "You will know `¬ (x ∉ A)` and want `x ∈ A`. What can you do when a direct proof
      seems out of reach?"
    hint (hidden := true) "Introduce the hypothesis, then assume the opposite of the goal."
    hint (hidden := true) "`intro h` then `by_contra hn`."
    intro h
    by_contra hn
    hint "Two hypotheses contradict each other."
    hint (hidden := true) "`exact h hn`."
    exact h hn
  · hint "`x ∉ A` means `x ∈ A → False`. What can you introduce?"
    hint (hidden := true) "Introduce both hypotheses: `intro h hn`."
    intro h hn
    hint "Two hypotheses contradict each other."
    hint (hidden := true) "`exact hn h`."
    exact hn h

/-!
# Conclusion

Complementing twice is double negation: `¬¬p ↔ p`, which needs the law of excluded middle (or
proof by contradiction).
-/
