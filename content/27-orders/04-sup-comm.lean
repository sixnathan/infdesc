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
id: orders.sup-comm
title: The supremum is commutative
disabled_tactics: simp
---

# Intro

Now upgrade the last level to an equation.

Recall that a lemma with hypotheses can be applied to proofs of them directly: for instance
`le_trans h1 h2` is a single term proving `a ≤ c`.
-/

/-- In a lattice, $a \sqcup b = b \sqcup a$. -/
theorem orders_sup_comm {α : Type} [Lattice α] (a b : α) : a ⊔ b = b ⊔ a := by
  hint "Combine the last two levels."
  hint (hidden := true) "Antisymmetry: `apply LE.le.antisymm`."
  apply LE.le.antisymm
  · hint "This is the last level."
    hint (hidden := true) "You can write the proof in one go as the term
    `sup_le le_sup_right le_sup_left`."
    hint (hidden := true) "Try `exact sup_le le_sup_right le_sup_left`."
    exact sup_le le_sup_right le_sup_left
  · hint "The same argument with the roles swapped."
    hint (hidden := true) "Try `exact sup_le le_sup_right le_sup_left`."
    exact sup_le le_sup_right le_sup_left

/-!
# Conclusion

Mathlib calls this `sup_comm`. It is in your inventory from the next level on, along with
`inf_comm` for infima.
-/
