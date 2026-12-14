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

The product distributes over intersection.
-/

/-- $A \times (B \cap C) = (A \times B) \cap (A \times C)$. -/
theorem setops_prod_inter {α β : Type} (A : Set α) (B C : Set β) :
    A ×ˢ (B ∩ C) = (A ×ˢ B) ∩ (A ×ˢ C) := by
  hint "A set identity. Remember the fast route?"
  hint (hidden := true) "Try `ext p`."
  ext p
  hint "Unfold all the memberships."
  hint (hidden := true) "Add `Set.mem_prod` to the `simp only` list."
  hint (hidden := true) "Try `simp only [Set.mem_prod, Set.mem_inter_iff]`."
  simp only [Set.mem_prod, Set.mem_inter_iff]
  hint "Is what's left pure logic?"
  hint (hidden := true) "Try `tauto`."
  tauto

/-!
# On paper
Let $p = (a, b)$ be an ordered pair. Then $p \in A \times (B \cap C)$ means $a \in A$ and ($b \in B$ and $b \in C$). And $p \in (A \times B) \cap (A \times C)$ means ($a \in A$ and $b \in B$) and ($a \in A$ and $b \in C$). These two conditions are logically equivalent. So the two sets have the same elements, and are equal.
-/
