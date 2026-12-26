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
id: gym-var-5.in-one-but-not-both
title: "In one but not both"
difficulty: 2
tags: sets
family: Undoing a step
needs: set-operations
---
-/

/-- The elements that are in exactly one of the two sets. -/
def diff {X : Type} (A B : Set X) : Set X := (A \ B) ∪ (B \ A)

/-- For sets $A, B$ let $A \mathbin{\triangle} B = (A \setminus B) \cup (B \setminus A)$. Then $(A \mathbin{\triangle} B) \mathbin{\triangle} B = A$, and if $A \mathbin{\triangle} B = C \mathbin{\triangle} B$, then $A = C$. -/
theorem var5_in_one_but_not_both {X : Type} (A B C : Set X) :
    diff (diff A B) B = A ∧ (diff A B = diff C B → A = C) := by
  hint (hidden := true) "Prove the first part for every $A$, so that you can use it twice in the second."
  hint (hidden := true) "For the first part, membership of one $x$ is a question of logic: is $x$ in $A$? In $B$?"
  hint (hidden := true) "Try `have key : ∀ S : Set X, diff (diff S B) B = S := by …`, with `ext x`, `by_cases hA : x ∈ S`, `by_cases hB : x ∈ B`."
  have key : ∀ S : Set X, diff (diff S B) B = S := by
    intro S
    ext x
    show (((x ∈ S ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ S)) ∧ x ∉ B) ∨
      (x ∈ B ∧ ¬ ((x ∈ S ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ S))) ↔ x ∈ S
    tauto
  constructor
  · exact key A
  · intro h
    have h2 : diff (diff A B) B = diff (diff C B) B := by rw [h]
    rw [key, key] at h2
    exact h2

/-!
# Conclusion
$A \mapsto A \mathbin{\triangle} B$ undoes itself, like a switch. So it can be cancelled, although unions and intersections cannot.

# On paper
An element $x$ is in $A \mathbin{\triangle} B$ if exactly one of $x \in A$, $x \in B$ holds. For $x \notin B$, $\triangle B$ changes nothing about $x$. For $x \in B$, it changes "in" to "out" and back. Either way, doing it twice leaves $x$ where it was. If $A \mathbin{\triangle} B = C \mathbin{\triangle} B$, do $\triangle B$ on both sides: $A = C$.
-/
