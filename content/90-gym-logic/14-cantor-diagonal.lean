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
id: gym-logic.cantor-diagonal
title: The diagonal set
difficulty: 2
tags: diagonal sets
disabled_theorems: Function.cantor_surjective Cardinal.cantor
needs: sets
---
-/

/-- For any $f : X \to \mathcal{P}(X)$, the set $D = \{x \in X \mid x \notin f(x)\}$ is not of the form $f(x)$. -/
theorem gym_cantor_diagonal {X : Type} (f : X → Set X) : ∀ x, f x ≠ {y | y ∉ f y} := by
  hint (hidden := true) "Suppose $f(x) = D$ and ask whether $x \\in f(x)$. Either answer contradicts itself."
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  have h : x ∈ f x ↔ x ∉ f x := by
    constructor
    · intro hin
      rw [hx] at hin
      exact hin
    · intro hout
      rw [hx]
      exact hout
  by_cases hm : x ∈ f x
  · exact h.mp hm hm
  · exact hm (h.mpr hm)

/-!
# On paper
Suppose $f(x) = D$ for some $x$. By definition of $D$, $x \in D$ if and only if $x \notin f(x)$,
that is, $x \in f(x) \iff x \notin f(x)$. If $x \in f(x)$, the equivalence gives $x \notin f(x)$;
if $x \notin f(x)$, it gives $x \in f(x)$. Both are contradictions, so $f(x) \ne D$ for every $x$.
Hence no function $X \to \mathcal{P}(X)$ is surjective.
-/
