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
id: gym-book-3.addition-principle
title: "The addition principle"
difficulty: 2
tags: combinatorics finite-sets
---
-/

open Finset

/-- If $U_0, \dots, U_{n-1}$ are pairwise disjoint finite sets, then $\left|\bigcup_{i<n} U_i\right| = \sum_{i<n} |U_i|$. (Book, Exercise 8.1.27) -/
theorem book3_addition_principle {α : Type} [DecidableEq α] (U : ℕ → Finset α)
    (hU : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (n : ℕ) :
    ((range n).biUnion U).card = ∑ i ∈ range n, (U i).card := by
  hint (hidden := true) "Induct on $n$. The new set $U_n$ is disjoint from $\\bigcup_{i<n} U_i$ (here pairwise disjointness is used), so the two-set addition principle applies."
  hint (hidden := true) "`Finset.range_add_one`, `Finset.biUnion_insert`, `Finset.sum_insert`, `Finset.card_union_of_disjoint` and `Finset.disjoint_biUnion_right`."
  hint (hidden := true) "Try `induction n with`."
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self,
      Finset.card_union_of_disjoint, ih]
    rw [Finset.disjoint_biUnion_right]
    intro i hi
    exact hU n i (by rw [Finset.mem_range] at hi; omega)

/-!
# On paper
Induct on $n$. For $n = 0$ both sides are $0$. Suppose the formula holds for $n$. Then
$\bigcup_{i<n+1} U_i = U_n \cup \bigcup_{i<n} U_i$, and these two sets are disjoint: an element of both would lie in
$U_n \cap U_i$ for some $i < n$, which is empty as $i \neq n$. By the addition principle for two disjoint sets and
the induction hypothesis, the size is $|U_n| + \sum_{i<n} |U_i| = \sum_{i<n+1} |U_i|$.
-/
