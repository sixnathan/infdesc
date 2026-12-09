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
id: set-operations.prod-inter
title: Products and intersections
blocked_theorems: Set.prod_inter
---

# Intro

The product distributes over intersection. Use the fast route from "Set identities are
tautologies", with `Set.mem_prod` added to the list of lemmas.
-/

/-- $A \times (B \cap C) = (A \times B) \cap (A \times C)$. -/
theorem setops_prod_inter {α β : Type} (A : Set α) (B C : Set β) :
    A ×ˢ (B ∩ C) = (A ×ˢ B) ∩ (A ×ˢ C) := by
  hint "`ext p` to compare pairs."
  ext p
  hint "Unfold with `simp only [Set.mem_prod, Set.mem_inter_iff]`."
  simp only [Set.mem_prod, Set.mem_inter_iff]
  hint (hidden := true) "`tauto`."
  tauto

/-!
# Conclusion

Products of more than two sets work the same way, with tuples instead of pairs.
-/
