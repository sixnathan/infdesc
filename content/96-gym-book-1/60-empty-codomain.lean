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
id: gym-book-1.empty-codomain
title: "Functions into the empty set"
difficulty: 1
tags: functions empty-set
needs: functions
---

# Intro

`Empty` is a type with no elements; `(e : Empty).elim` proves anything from an element of it.
-/

/-- If $f : X \to \emptyset$, then $X$ is empty and $f$ is the only function $X \to \emptyset$. (Book, Exercise 3.E.3) -/
theorem book1_empty_codomain {X : Type} (f : X → Empty) : (X → False) ∧ ∀ g : X → Empty, f = g := by
  hint (hidden := true) "Any $x \\in X$ would give $f(x) \\in \\emptyset$."
  hint (hidden := true) "For uniqueness use `funext x`; the value `f x` is then a contradiction."
  hint (hidden := true) "Try `constructor`, then `intro x` and `exact (f x).elim`."
  constructor
  · intro x
    exact (f x).elim
  · intro g
    funext x
    exact (f x).elim

/-!
# On paper
If $x \in X$, then $f(x) \in \emptyset$, which is impossible; so $X$ is empty. Any two functions $f, g : X \to \emptyset$ are equal, since $f(x) = g(x)$ holds vacuously for all $x \in X$. So the only function with empty codomain is the empty function $\emptyset \to \emptyset$.
-/
