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
id: gym-book-3.symmetric-difference-finite
title: "Finite symmetric differences"
difficulty: 2
tags: sets finite-sets
needs: countable
goal_form: intro h1 h2
---
-/

/-- Let $A, B, C$ be sets. If $A \mathbin{\triangle} B$ and $B \mathbin{\triangle} C$ are finite, then $A \mathbin{\triangle} C$ is finite, where $A \mathbin{\triangle} B = (A \setminus B) \cup (B \setminus A)$. (Book, Exercise 8.E.3) -/
theorem book3_symmetric_difference_finite {α : Type} (A B C : Set α) :
    (A \ B ∪ B \ A).Finite → (B \ C ∪ C \ B).Finite → (A \ C ∪ C \ A).Finite := by
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint (hidden := true) "$A \\mathbin{\\triangle} C \\subseteq (A \\mathbin{\\triangle} B) \\cup (B \\mathbin{\\triangle} C)$: split on whether $x \\in B$. Subsets of finite sets are finite."
  hint (hidden := true) "`(h1.union h2).subset` leaves the inclusion; after `simp only [Set.mem_union, Set.mem_sdiff]`, `by_cases hB : x ∈ B <;> tauto`."
  hint (hidden := true) "Try `apply (h1.union h2).subset`."
  apply (h1.union h2).subset
  intro x hx
  simp only [Set.mem_union, Set.mem_sdiff] at hx ⊢
  by_cases hB : x ∈ B <;> tauto

/-!
# On paper
Let $x \in A \mathbin{\triangle} C$, say $x \in A$, $x \notin C$ (the other case is symmetric). If $x \in B$ then $x \in B \setminus C$; if
$x \notin B$ then $x \in A \setminus B$. Either way $x \in (A \mathbin{\triangle} B) \cup (B \mathbin{\triangle} C)$. So $A \mathbin{\triangle} C$ is a subset of a
union of two finite sets, which is finite, and subsets of finite sets are finite.
-/
