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
id: gym-book-3.proper-subset-smaller
title: "Proper subsets are smaller"
difficulty: 1
tags: combinatorics finite-sets
---
-/

/-- Always, sometimes or never: for a finite set $X$, some proper subset $U \subsetneq X$ has $|U| = |X|$. Never. (Book, Exercise 8.E.27) -/
theorem book3_proper_subset_smaller {α : Type} (X U : Finset α) (h : U ⊂ X) : U.card ≠ X.card := by
  hint (hidden := true) "$X$ contains an element $a \\notin U$, so $U \\subseteq X \\setminus \\{a\\}$, which has $|X| - 1$ elements."
  hint (hidden := true) "`Finset.card_lt_card h`."
  hint (hidden := true) "Try `have := Finset.card_lt_card h`."
  have := Finset.card_lt_card h
  omega

/-!
# On paper
Since $U \subsetneq X$, there is $a \in X \setminus U$. Then $U \subseteq X \setminus \{a\}$, so $|U| \leq |X \setminus \{a\}| = |X| - 1 < |X|$.
So no proper subset of a finite set has the same size.
-/
