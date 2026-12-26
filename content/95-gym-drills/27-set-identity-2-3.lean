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
id: gym-drills.set-identity-2-3
title: A set identity in 3 sets (3)
disabled_tactics: simp norm_num
difficulty: 1
tags: sets
needs: set-operations
---
-/

/-- For all sets $A, B, C$ (of natural numbers): $(B \cup A^c) \cap C = ((B \cup A^c) \setminus C^c) \cap C$. -/
theorem drill_set_identity_2_3 (A B C : Set ℕ) : (B ∪ Aᶜ) ∩ C = ((B ∪ Aᶜ) \ Cᶜ) ∩ C := by
  hint (hidden := true) "Fix an element $x$ and compare the two memberships: each is a statement of logic about $x$ being in A, B, C."
  hint (hidden := true) "After `ext x`, unfold the memberships with `rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff]`; `tauto` finishes."
  hint (hidden := true) "Try `ext x`."
  ext x
  rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff,
    Set.mem_compl_iff]
  tauto

/-!
# On paper
Let $x$ be arbitrary, and write $a$ for "$x \in A$", $b$ for "$x \in B$", $c$ for "$x \in C$", with $a'$ for its negation. Unfolding union as "or", intersection as "and", difference as "and not" and complement as "not", membership in either side is a propositional formula in $a$, $b$, $c$. Going through the 8 cases, each formula is true exactly in the cases $a'b'c$, $a'bc$, $abc$. So $x$ lies in the left side iff it lies in the right side, and by extensionality the sets are equal.
-/
