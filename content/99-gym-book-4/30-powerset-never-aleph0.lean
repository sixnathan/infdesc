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
id: gym-book-4.powerset-never-aleph0
title: "A power set is never countably infinite"
difficulty: 2
tags: cardinality
needs: cardinality
---
-/

open Cardinal

/-- For every set $X$, $|\mathcal{P}(X)| \ne \aleph_0$. (Book, Exercise 10.E.48) -/
theorem book4_powerset_never_aleph0 (α : Type) : #(Set α) ≠ ℵ₀ := by
  hint (hidden := true) "If $X$ is finite, so is $\\mathcal{P}(X)$. If $X$ is infinite, then $\\aleph_0 \\le |X| < |\\mathcal{P}(X)|$."
  hint (hidden := true) "`by_cases hfin : Finite α`; `lt_aleph0_of_finite`; `not_finite_iff_infinite`, `aleph0_le_mk`, `mk_set` and `cantor`."
  hint (hidden := true) "Try `by_cases hfin : Finite α`."
  by_cases hfin : Finite α
  · have : #(Set α) < ℵ₀ := lt_aleph0_of_finite (Set α)
    exact this.ne
  · rw [not_finite_iff_infinite] at hfin
    have h1 : ℵ₀ ≤ #α := aleph0_le_mk α
    have h2 : #α < #(Set α) := by
      rw [mk_set]
      exact cantor _
    exact (lt_of_le_of_lt h1 h2).ne.symm

/-!
# On paper
If $X$ is finite with $n$ elements, then $\mathcal{P}(X)$ is finite with $2^n$ elements, so $|\mathcal{P}(X)| < \aleph_0$. If $X$ is infinite, then $\aleph_0 \le |X|$, and Cantor's theorem gives $|X| < |\mathcal{P}(X)|$, so $|\mathcal{P}(X)| > \aleph_0$. Either way $|\mathcal{P}(X)| \ne \aleph_0$: the conclusion is never true.
-/
