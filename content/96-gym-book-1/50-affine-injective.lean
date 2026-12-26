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
id: gym-book-1.affine-injective
title: "Affine maps are injective"
difficulty: 1
tags: injective
needs: injections
goal_form: intro hb
---
-/

/-- Let $a, b \in \mathbb{R}$ with $b \ne 0$. Then $f : \mathbb{R} \to \mathbb{R}$, $f(t) = a + bt$ is injective. (Book, Exercise 3.2.8) -/
theorem book1_affine_injective (a b : ℝ) :
    b ≠ 0 → Function.Injective (fun t : ℝ ↦ a + b * t) := by
  hint (hidden := true) "Try `intro hb`."
  intro hb
  hint (hidden := true) "From $a + bs = a + bt$ get $b(s - t) = 0$, and $b \\ne 0$."
  hint (hidden := true) "`mul_eq_zero.mp` splits $b(s - t) = 0$ into two cases."
  hint (hidden := true) "Try `intro s t h`."
  intro s t h
  have h' : b * (s - t) = 0 := by
    have h2 : a + b * s = a + b * t := h
    linarith
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact absurd h0 hb
  · linarith

/-!
# On paper
Let $s, t \in \mathbb{R}$ with $a + bs = a + bt$. Subtracting $a$ gives $bs = bt$, so $b(s - t) = 0$. Since $b \ne 0$, $s - t = 0$, i.e. $s = t$. So $f$ is injective.
-/
