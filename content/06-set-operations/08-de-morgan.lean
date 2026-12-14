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

De Morgan's laws, `¬(p ∨ q) ↔ ¬p ∧ ¬q` and `¬(p ∧ q) ↔ ¬p ∨ ¬q`, each give a law for sets.
Prove the first by hand: good practice with `∨`, `∧` and `¬` together.
-/

/-- De Morgan: $(A \cup B)^c = A^c \cap B^c$. -/
theorem setops_compl_union {α : Type} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Try `ext x`."
  ext x
  hint "Unfold every membership."
  hint (hidden := true) "`Set.mem_compl_iff` three times, `Set.mem_inter_iff`, `Set.mem_union`."
  hint (hidden := true) "Try `rw [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_compl_iff, Set.mem_union]`."
  rw [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_compl_iff, Set.mem_union]
  hint "Two directions."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Assume the left side. What do you then need to show?"
    hint (hidden := true) "Try `intro h`, then `constructor`."
    intro h
    constructor
    · intro ha
      hint "The goal is `False`. Which hypothesis could produce it?"
      hint (hidden := true) "Try `apply h`, then `left` and `exact ha`."
      apply h
      left
      exact ha
    · intro hb
      apply h
      right
      exact hb
  · hint "What may you assume here, including from the `¬`?"
    hint (hidden := true) "Assume both negations, then the disjunction, and split it."
    hint (hidden := true) "Try `rintro ⟨hna, hnb⟩ h`, then `rcases h with ha | hb`."
    rintro ⟨hna, hnb⟩ h
    rcases h with ha | hb
    · exact hna ha
    · exact hnb hb

/-!
# Conclusion

The library has `Set.compl_union`, and the other law as `Set.compl_inter : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ`.

# On paper
We show that $x \in (A \cup B)^c \Leftrightarrow x \in A^c \cap B^c$ for every $x$. ($\Rightarrow$) Suppose $x \notin A \cup B$. If $x \in A$, then $x \in A \cup B$, a contradiction; so $x \notin A$. Likewise $x \notin B$. Hence $x \in A^c \cap B^c$. ($\Leftarrow$) Suppose $x \notin A$ and $x \notin B$, and suppose for contradiction that $x \in A \cup B$. Then $x \in A$ or $x \in B$, and each case contradicts an assumption. So $x \notin A \cup B$.
-/
