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
needs: finite-sets
goal_form: intro hf
---
-/

/-- Let $f : \mathbb{R} \to \mathbb{R}$ satisfy $f(x + y) = f(x) + f(y)$ for all $x, y$. Then there is $a \in \mathbb{R}$ with $f(n) = an$ for every integer $n$, that is, $f(m) = am$ and $f(-m) = a \cdot (-m)$ for all $m \in \mathbb{N}$. (Book, Exercise 4.E.14(b)) -/
theorem gym_book2_additive_integers (f : ℝ → ℝ) :
    (∀ x y, f (x + y) = f x + f y) → ∃ a : ℝ, ∀ m : ℕ, f m = a * m ∧ f (-m) = a * (-m) := by
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint (hidden := true) "Take $a = f(1)$. Do the natural numbers by induction, then use $f(-x) = -f(x)$, which follows from $f(x) + f(-x) = f(0) = 0$."
  hint (hidden := true) "Try `have h0 : f 0 = 0`, then `have hneg : ∀ x, f (-x) = -f x` and `have hnat : ∀ m : ℕ, f m = f 1 * m`."
  hint (hidden := true) "Finally `use f 1`, `intro m`, and combine `hnat m` with `hneg`."
  have h0 : f 0 = 0 := by
    have h := hf 0 0
    rw [add_zero] at h
    linarith
  have hneg : ∀ x, f (-x) = -f x := by
    intro x
    have h := hf x (-x)
    have e : x + -x = 0 := by ring
    rw [e, h0] at h
    linarith
  have hnat : ∀ m : ℕ, f m = f 1 * m := by
    intro m
    induction m with
    | zero => simp [h0]
    | succ k ih =>
      push_cast
      rw [hf, ih]
      ring
  use f 1
  intro m
  constructor
  · exact hnat m
  · rw [hneg, hnat]
    ring

/-!
# On paper
Let $a = f(1)$. As in part (a), $f(0) = 0$ and $f(m) = am$ for $m \in \mathbb{N}$ by induction. For any $x$, $f(x) + f(-x) = f(0) = 0$, so $f(-x) = -f(x)$. Every integer is $m$ or $-m$ with $m \in \mathbb{N}$, and $f(-m) = -f(m) = -am = a(-m)$.
-/
