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

Upgrade the last level to an equation. A lemma applied to proofs is a single term: `le_trans h1 h2`
proves `a ≤ c`.
-/

/-- In a lattice, $a \sqcup b = b \sqcup a$. -/
theorem orders_sup_comm {α : Type} [Lattice α] (a b : α) : a ⊔ b = b ⊔ a := by
  hint "Combine the last two levels."
  hint (hidden := true) "Try `apply LE.le.antisymm`."
  apply LE.le.antisymm
  · hint "This is the last level."
    hint (hidden := true) "Write the proof in one go, as a term."
    hint (hidden := true) "Try `exact sup_le le_sup_right le_sup_left`."
    exact sup_le le_sup_right le_sup_left
  · hint "The same argument with the roles swapped."
    hint (hidden := true) "Try `exact sup_le le_sup_right le_sup_left`."
    exact sup_le le_sup_right le_sup_left

/-!
# Conclusion

Mathlib calls this `sup_comm`. It joins your inventory next level, with `inf_comm` for infima.

# On paper
By antisymmetry we prove two inequalities. The previous result, applied to $a$ and $b$, gives $a ⊔ b \le b ⊔ a$: the element $b ⊔ a$ lies above $a$ and above $b$, so it lies above their least upper bound. The same argument with $a$ and $b$ swapped gives $b ⊔ a \le a ⊔ b$. Hence $a ⊔ b = b ⊔ a$.
-/
