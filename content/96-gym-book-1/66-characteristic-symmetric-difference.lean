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
id: gym-book-1.characteristic-symmetric-difference
title: "Characteristic function of a symmetric difference"
difficulty: 2
tags: functions characteristic-functions symmetric-difference
needs: functions
---

# Intro

`χ A x = if x ∈ A then 1 else 0`, in `ℕ`. Use `unfold χ`, `by_cases`, and `ite_eq_left` / `ite_eq_right`. `symmDiff U V` is $U \triangle V$.
-/

open Classical in
/-- The characteristic function of a set `A`: `1` on `A` and `0` elsewhere. -/
noncomputable def χ {X : Type} (A : Set X) (x : X) : ℕ := if x ∈ A then 1 else 0

/-- For $U, V \subseteq X$: $\chi_{U \triangle V} = \chi_U + \chi_V - 2\chi_U\chi_V$. (Book, Exercise 3.E.10) -/
theorem book1_characteristic_symmetric_difference {X : Type} (U V : Set X) :
    χ (symmDiff U V) = fun x ↦ χ U x + χ V x - 2 * χ U x * χ V x := by
  hint (hidden := true) "Four cases on whether $x \\in U$ and $x \\in V$. Only in the case 'both' does the correction $2\\chi_U\\chi_V$ matter."
  hint (hidden := true) "In each case get `x ∈ symmDiff U V` or its negation with `rw [Set.mem_symmDiff]` and `tauto`, then rewrite the three `if`s."
  hint (hidden := true) "Try `funext x`, then `unfold χ` and `by_cases hu : x ∈ U`."
  funext x
  unfold χ
  by_cases hu : x ∈ U
  · by_cases hv : x ∈ V
    · have h : x ∉ symmDiff U V := by
        rw [Set.mem_symmDiff]
        tauto
      rw [ite_eq_right h, ite_eq_left hu, ite_eq_left hv]
    · have h : x ∈ symmDiff U V := by
        rw [Set.mem_symmDiff]
        tauto
      rw [ite_eq_left h, ite_eq_left hu, ite_eq_right hv]
  · by_cases hv : x ∈ V
    · have h : x ∈ symmDiff U V := by
        rw [Set.mem_symmDiff]
        tauto
      rw [ite_eq_left h, ite_eq_right hu, ite_eq_left hv]
    · have h : x ∉ symmDiff U V := by
        rw [Set.mem_symmDiff]
        tauto
      rw [ite_eq_right h, ite_eq_right hu, ite_eq_right hv]

/-!
# On paper
Let $x \in X$. If $x$ is in both, it is not in $U \triangle V$, and $1 + 1 - 2 = 0$. If it is in exactly one, it is in $U \triangle V$, and $1 + 0 - 0 = 1$ (or $0 + 1 - 0$). If it is in neither, both sides are $0$. So the functions agree everywhere. Equivalently $\chi_{U \triangle V} = |\chi_U - \chi_V|$, and also $\chi_U + \chi_V \bmod 2$.
-/
