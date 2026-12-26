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
id: gym-book-1.characteristic-even
title: "Even characteristic functions"
difficulty: 3
tags: functions images characteristic-functions
needs: functions
---

# Intro

`χ A x = if x ∈ A then 1 else 0`, in `ℕ`. Use `unfold χ`, `by_cases`, and `ite_eq_left` / `ite_eq_right`.
-/

open Classical in
/-- The characteristic function of a set `A`: `1` on `A` and `0` elsewhere. -/
noncomputable def χ {X : Type} (A : Set X) (x : X) : ℕ := if x ∈ A then 1 else 0

/-- Let $U \subseteq \mathbb{R}$. Then $\chi_U$ is an even function if and only if $U = \{-u \mid u \in U\}$. (Book, Exercise 3.E.7(a)) -/
theorem book1_characteristic_even (U : Set ℝ) : (∀ x, χ U (-x) = χ U x) ↔ U = (fun u ↦ -u) '' U := by
  hint (hidden := true) "$\\chi_U$ is even iff $-x \\in U \\Leftrightarrow x \\in U$ for every $x$. And $U = \\{-u \\mid u \\in U\\}$ says the same."
  hint (hidden := true) "In ($\\Rightarrow$), get $-x \\in U$ by contradiction: otherwise the even equation reads $0 = 1$. In ($\\Leftarrow$), first prove `key : -x ∈ U ↔ x ∈ U`."
  hint (hidden := true) "Try `constructor`, then `intro h` and `ext x`."
  constructor
  · intro h
    ext x
    constructor
    · intro hx
      refine ⟨-x, ?_, neg_neg x⟩
      have hx' := h x
      unfold χ at hx'
      by_contra hn
      rw [ite_eq_right hn, ite_eq_left hx] at hx'
      exact absurd hx' (by norm_num)
    · rintro ⟨u, hu, rfl⟩
      have hu' := h u
      unfold χ at hu'
      by_contra hn
      rw [ite_eq_right hn, ite_eq_left hu] at hu'
      exact absurd hu' (by norm_num)
  · intro hU x
    have key : -x ∈ U ↔ x ∈ U := by
      constructor
      · intro hx
        rw [hU]
        exact ⟨-x, hx, neg_neg x⟩
      · intro hx
        rw [hU] at hx
        obtain ⟨u, hu, hux⟩ := hx
        rw [← hux, neg_neg]
        exact hu
    unfold χ
    by_cases hx : x ∈ U
    · rw [ite_eq_left (key.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (fun h ↦ hx (key.mp h)), ite_eq_right hx]

/-!
# On paper
Write $-U = \{-u \mid u \in U\}$.

($\Rightarrow$) If $x \in U$, then $\chi_U(-x) = \chi_U(x) = 1$, so $-x \in U$ and $x = -(-x) \in -U$. If $x = -u$ with $u \in U$, then $\chi_U(x) = \chi_U(u) = 1$, so $x \in U$. Hence $U = -U$.

($\Leftarrow$) If $U = -U$, then $-x \in U$ iff $x \in U$ for every $x$: if $-x \in U$ then $x = -(-x) \in -U = U$, and if $x \in U = -U$, $x = -u$ with $u \in U$, so $-x = u \in U$. Then $\chi_U(-x) = \chi_U(x)$ in both cases.
-/
