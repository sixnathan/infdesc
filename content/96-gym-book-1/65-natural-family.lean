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
id: gym-book-1.natural-family
title: "A family commuting with every map"
difficulty: 2
tags: functions composition
needs: functions
goal_form: intro h
---

# Intro

Here $[n] = \{0, \dots, n - 1\}$ is `Fin n`, and the family is `θ : (n : ℕ) → Fin n → Fin n`.
-/

/-- Let $\theta_n : [n] \to [n]$ ($n \in \mathbb{N}$) satisfy $f \circ \theta_m = \theta_n \circ f$ for all $f : [m] \to [n]$. Then $\theta_n = \mathrm{id}_{[n]}$ for all $n$. (Book, Exercise 3.E.9) -/
theorem book1_natural_family (θ : (n : ℕ) → Fin n → Fin n) :
    (∀ (m n : ℕ) (f : Fin m → Fin n), f ∘ θ m = θ n ∘ f) → ∀ n, θ n = id := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "To see $\\theta_n(k) = k$, take $m = 1$ and the constant map $f : [1] \\to [n]$ with value $k$."
  hint (hidden := true) "`congrFun (h 1 n (fun _ ↦ k)) 0` evaluates both sides at $0 \\in [1]$; `simp only [Function.comp_apply]` tidies it."
  hint (hidden := true) "Try `intro n`, then `funext k`."
  intro n
  funext k
  have hk := congrFun (h 1 n (fun _ ↦ k)) 0
  simp only [Function.comp_apply] at hk
  exact hk.symm

/-!
# On paper
Let $n \in \mathbb{N}$ and $k \in [n]$. Let $f : [1] \to [n]$ be the constant function with value $k$. The hypothesis with $m = 1$ gives $f(\theta_1(0)) = \theta_n(f(0))$. The left side is $k$, since $f$ is constant, and the right side is $\theta_n(k)$. So $\theta_n(k) = k$ for every $k$, i.e. $\theta_n = \mathrm{id}_{[n]}$.
-/
