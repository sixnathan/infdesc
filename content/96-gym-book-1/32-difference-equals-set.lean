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
id: gym-book-1.difference-equals-set
title: "When X minus A is A"
difficulty: 2
tags: sets difference
needs: set-operations
goal_form: intro h
---
-/

/-- For all sets $A$ and $X$: if $X \setminus A = A$, then $A = \emptyset$. (Book, Exercise 2.E.5(c)) -/
theorem book1_difference_equals_set {α : Type} (X A : Set α) :
    X \ A = A → A = ∅ := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "If $x \\in A$, then $x \\in X \\setminus A$ (rewrite with the hypothesis), so $x \\notin A$."
  hint (hidden := true) "Try `ext x`, then `constructor`."
  ext x
  constructor
  · intro ha
    have hx : x ∈ X \ A := by
      rw [h]
      exact ha
    exact absurd ha hx.2
  · intro hx
    exact absurd hx (Set.notMem_empty x)

/-!
# On paper
Suppose $X \setminus A = A$ and let $x \in A$. Then $x \in X \setminus A$, so in particular $x \notin A$: a contradiction. So $A$ has no elements, i.e. $A = \emptyset$. (The other parts of this exercise are false in general: for example $X \setminus A = \emptyset$ only says $X \subseteq A$.)
-/
