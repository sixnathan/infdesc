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
id: gym-book-2.additive-naturals
title: Additive functions on ℕ
difficulty: 2
tags: induction functional-equations
needs: finite-sets
goal_form: intro hf
---
-/

/-- Let $f : \mathbb{R} \to \mathbb{R}$ satisfy $f(x + y) = f(x) + f(y)$ for all $x, y$. Then there is $a \in \mathbb{R}$ with $f(n) = an$ for all $n \in \mathbb{N}$. (Book, Exercise 4.E.14(a)) -/
theorem gym_book2_additive_naturals (f : ℝ → ℝ) :
    (∀ x y, f (x + y) = f x + f y) → ∃ a : ℝ, ∀ n : ℕ, f n = a * n := by
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint (hidden := true) "Take $a = f(1)$ and induct on $n$. For $n = 0$, $f(0) = f(0) + f(0)$."
  hint (hidden := true) "In the step, `push_cast` and then `rw [hf, ih]`."
  hint (hidden := true) "Try `refine ⟨f 1, fun n => ?_⟩`."
  refine ⟨f 1, fun n => ?_⟩
  induction n with
  | zero =>
    have h := hf 0 0
    rw [add_zero] at h
    push_cast
    linarith
  | succ k ih =>
    push_cast
    rw [hf, ih]
    ring

/-!
# On paper
Let $a = f(1)$. By induction on $n$: from $f(0) = f(0 + 0) = 2f(0)$ we get $f(0) = 0 = a \cdot 0$. If $f(k) = ak$, then $f(k + 1) = f(k) + f(1) = ak + a = a(k+1)$.
-/
