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
id: gym-book-3.finitely-many-subsets
title: "Finite sets have finitely many subsets"
difficulty: 1
tags: combinatorics finite-sets
---
-/

/-- True or false: there is a finite set with infinitely many subsets. False. (Book, Exercise 8.E.24) -/
theorem book3_finitely_many_subsets {α : Type} : ¬ ∃ X : Set α, X.Finite ∧ (Set.powerset X).Infinite := by
  hint (hidden := true) "A set with $n$ elements has $2^n$ subsets."
  hint (hidden := true) "`Set.Finite.powerset`."
  hint (hidden := true) "Try `rintro ⟨X, hX, hP⟩`."
  rintro ⟨X, hX, hP⟩
  exact hP hX.powerset

/-!
# On paper
Let $X$ be finite with $|X| = n$. A subset $U \subseteq X$ is determined by deciding, for each of the $n$ elements of $X$, whether
it belongs to $U$. By the multiplication principle there are exactly $2^n$ ways to do this, so $\mathcal{P}(X)$ has $2^n$
elements and is finite. Hence no finite set has infinitely many subsets.
-/
