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
id: gym-book-2.additive-integers
title: Additive functions on ℤ
difficulty: 2
tags: induction functional-equations
---
-/

/-- Let $f : \mathbb{R} \to \mathbb{R}$ satisfy $f(x + y) = f(x) + f(y)$ for all $x, y$. Then there is $a \in \mathbb{R}$ with $f(n) = an$ for all $n \in \mathbb{Z}$. (Book, Exercise 4.E.14(b)) -/
theorem gym_book2_additive_integers (f : ℝ → ℝ) (hf : ∀ x y, f (x + y) = f x + f y) :
    ∃ a : ℝ, ∀ n : ℤ, f n = a * n := by
  hint (hidden := true) "Take $a = f(1)$. Do the natural numbers by induction, then use $f(-x) = -f(x)$, which follows from $f(x) + f(-x) = f(0) = 0$."
  hint (hidden := true) "`Int.eq_nat_or_neg n` writes `n` as `↑m` or `-↑m` for a natural `m`."
  hint (hidden := true) "Try `have h0 : f 0 = 0`."
  have h0 : f 0 = 0 := by
    have h := hf 0 0
    rw [add_zero] at h
    linarith
  have hneg : ∀ x, f (-x) = -f x := by
    intro x
    have h := hf x (-x)
    rw [add_neg_cancel, h0] at h
    linarith
  have hnat : ∀ m : ℕ, f m = f 1 * m := by
    intro m
    induction m with
    | zero => simp [h0]
    | succ k ih =>
      push_cast
      rw [hf, ih]
      ring
  refine ⟨f 1, fun n => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · push_cast
    exact hnat m
  · push_cast
    rw [hneg, hnat]
    ring

/-!
# On paper
Let $a = f(1)$. As in part (a), $f(0) = 0$ and $f(m) = am$ for $m \in \mathbb{N}$ by induction. For any $x$, $f(x) + f(-x) = f(0) = 0$, so $f(-x) = -f(x)$. Every integer is $m$ or $-m$ with $m \in \mathbb{N}$, and $f(-m) = -f(m) = -am = a(-m)$.
-/
