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
id: gym-book-3.finite-union-finite
title: "Finite unions of finite sets"
difficulty: 2
tags: finite-sets
needs: countable
goal_form: intro h
---
-/

/-- The union of finitely many finite sets is finite. (Book, Exercise 8.E.22) -/
theorem book3_finite_union_finite {α : Type} (U : ℕ → Set α) (n : ℕ) :
    (∀ i < n, (U i).Finite) → (⋃ i < n, U i).Finite := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Induct on $n$: $\\bigcup_{i<n+1} U_i = \\bigcup_{i<n} U_i \\cup U_n$, and a union of two finite sets is finite."
  hint (hidden := true) "Prove the set equation with `ext x` and `simp only [Set.mem_iUnion, Set.mem_union, exists_prop]`; then `Set.Finite.union`."
  hint (hidden := true) "Try `induction n with`."
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (⋃ i < n + 1, U i) = (⋃ i < n, U i) ∪ U n := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨i, hi, hx⟩
        by_cases hin : i < n
        · left
          exact ⟨i, hin, hx⟩
        · right
          rw [show n = i by omega]
          exact hx
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, by omega, hx⟩
        · exact ⟨n, by omega, hx⟩
    rw [e]
    exact (ih (fun i hi => h i (by omega))).union (h n (by omega))

/-!
# On paper
Induct on the number $n$ of sets. With none, the union is empty, hence finite. If $\bigcup_{i<n} U_i$ is finite, then
$\bigcup_{i<n+1} U_i = \left(\bigcup_{i<n} U_i\right) \cup U_n$ is a union of two finite sets, and $|A \cup B| \leq |A| + |B|$, so it is finite.
-/
