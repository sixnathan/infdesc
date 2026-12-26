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
id: gym-book-2.surjective-induction
title: Induction along a surjection
difficulty: 1
tags: induction true-false
needs: induction injections
goal_form: intro hf p h0 hs
---
-/

/-- Given a surjection $f : \mathbb{N} \to X$ and a predicate $p$ on $X$, if $p(f(0))$ and $p(f(n)) \Rightarrow p(f(n+1))$ for all $n$, then $p(x)$ for all $x \in X$. (Book, Exercise 4.E.28) -/
theorem gym_book2_surjective_induction {X : Type*} (f : ℕ → X) :
    Function.Surjective f → ∀ (p : X → Prop), p (f 0) → (∀ n, p (f n) → p (f (n + 1))) → ∀ x, p x := by
  hint (hidden := true) "Try `intro hf p h0 hs`."
  intro hf p h0 hs
  hint (hidden := true) "Write $x = f(n)$ and induct on $n$."
  hint (hidden := true) "Try `intro x` and then `obtain ⟨n, rfl⟩ := hf x`."
  intro x
  obtain ⟨n, rfl⟩ := hf x
  induction n with
  | zero => exact h0
  | succ k ih => exact hs k ih

/-!
# On paper
True. By induction, $p(f(n))$ holds for every $n \in \mathbb{N}$: it holds for $n = 0$, and passes from $n$ to $n + 1$. Given $x \in X$, surjectivity gives $n$ with $f(n) = x$, so $p(x)$ holds.
-/
