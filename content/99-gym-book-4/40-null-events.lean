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
id: gym-book-4.null-events
title: "Must a null event be empty?"
difficulty: 2
tags: probability
needs: probability
---

# Intro

A finite probability space `S : FinProb Ω` gives each outcome a weight $p(\omega) \ge 0$, summing to $1$; `S.P A` $= \sum_{\omega \in A} p(\omega)$. (The book allows countable $\Omega$.) The answer is "sometimes"; we give a space where it holds and one where it fails.
-/

/-- A finite probability space on `Ω`: a weight `p ω ≥ 0` for each outcome, summing to `1`. -/
structure FinProb (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1

/-- The probability of an event: the total weight of its outcomes. -/
noncomputable def FinProb.P {Ω : Type} [Fintype Ω] (S : FinProb Ω) (A : Finset Ω) : ℝ :=
  ∑ ω ∈ A, S.p ω

/-- There is a probability space in which the only event of probability $0$ is $\varnothing$, and another with a nonempty event of probability $0$. (Book, Exercise 11.E.6) -/
theorem book4_null_events : (∃ S : FinProb Bool, ∀ A : Finset Bool, S.P A = 0 → A = ∅) ∧
    (∃ S : FinProb Bool, ∃ A : Finset Bool, S.P A = 0 ∧ A ≠ ∅) := by
  hint (hidden := true) "A fair coin (both weights $\\frac12$) has no nonempty null event. A coin that always lands `true` makes $\\{\\mathsf{false}\\}$ a null event."
  hint (hidden := true) "A space is a triple: `⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩`. `Finset.sum_const` and `nsmul_eq_mul` compute $P(A) = |A| \\cdot \\frac12$."
  hint (hidden := true) "Try `constructor`, then `refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩, fun A hA => ?_⟩`."
  constructor
  · refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩, fun A hA => ?_⟩
    unfold FinProb.P at hA
    rw [Finset.sum_const, nsmul_eq_mul] at hA
    simp at hA
    exact hA
  · refine ⟨⟨fun b => if b then 1 else 0, fun b => by cases b <;> norm_num, by simp⟩, {false}, ?_, ?_⟩
    · simp [FinProb.P]
    · simp

/-!
# On paper
Sometimes. For a fair coin, $\Omega = \{\mathsf{t}, \mathsf{f}\}$ with both weights $\frac12$, an event $A$ has $P(A) = \frac{|A|}{2}$, which is $0$ only when $A = \varnothing$. For a coin with weights $p(\mathsf{t}) = 1$ and $p(\mathsf{f}) = 0$ (non-negative, summing to $1$), the event $\{\mathsf{f}\}$ is nonempty but has probability $0$.
-/
