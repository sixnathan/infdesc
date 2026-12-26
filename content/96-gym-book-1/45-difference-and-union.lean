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
id: gym-book-1.difference-and-union
title: Difference and union
difficulty: 2
tags: sets difference union
needs: set-operations
goal_form: intro h hYZ
---
-/

/-- Let $X, Y, Z$ be sets with $X \setminus Y = Z$ and $Y \subseteq Z$. Then $X = Y \cup Z$. (Book, Exercise 2.E.40) -/
theorem book1_difference_and_union {α : Type} (X Y Z : Set α) :
    X \ Y = Z → Y ⊆ Z → X = Y ∪ Z := by
  hint (hidden := true) "Try `intro h hYZ`."
  intro h hYZ
  hint (hidden := true) "The hypotheses force $Y = \\emptyset$: an element of $Y$ would be in $Z = X \\setminus Y$, hence not in $Y$."
  hint (hidden := true) "For $\\subseteq$, split on `x ∈ Y` with `by_cases`. Rewrite with `← h` to turn `Z` into `X \\ Y`."
  hint (hidden := true) "Try `ext x`, then `constructor`."
  ext x
  constructor
  · intro hx
    by_cases hy : x ∈ Y
    · exact Or.inl hy
    · right
      rw [← h]
      exact ⟨hx, hy⟩
  · rintro (hy | hz)
    · have hz := hYZ hy
      rw [← h] at hz
      exact absurd hy hz.2
    · rw [← h] at hz
      exact hz.1

/-!
# On paper
($\subseteq$) Let $x \in X$. If $x \in Y$, then $x \in Y \cup Z$. Otherwise $x \in X \setminus Y = Z$.

($\supseteq$) If $x \in Z = X \setminus Y$, then $x \in X$. If $x \in Y$, then $x \in Z = X \setminus Y$ because $Y \subseteq Z$, so $x \notin Y$, a contradiction; this case cannot occur.

So the conclusion always holds. In fact the hypotheses force $Y = \emptyset$ and $Z = X$.
-/
