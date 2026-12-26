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
id: gym-book-4.self-independent
title: "When is an event independent of itself?"
difficulty: 2
tags: probability
needs: probability
---

# Intro

A finite probability space `S : FinProb Ω` gives each outcome a weight $p(\omega) \ge 0$, summing to $1$; `S.P A` $= \sum_{\omega \in A} p(\omega)$. (The book allows countable $\Omega$.) The book asks for the condition; the answer is $P(A) \in \{0, 1\}$.
-/

/-- A finite probability space on `Ω`: a weight `p ω ≥ 0` for each outcome, summing to `1`. -/
structure FinProb (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1

/-- The probability of an event: the total weight of its outcomes. -/
noncomputable def FinProb.P {Ω : Type} [Fintype Ω] (S : FinProb Ω) (A : Finset Ω) : ℝ :=
  ∑ ω ∈ A, S.p ω

/-- Independent events: $P(A \cap B) = P(A)\,P(B)$. -/
def FinProb.Indep {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : FinProb Ω) (A B : Finset Ω) : Prop :=
  S.P (A ∩ B) = S.P A * S.P B

/-- An event $A$ is independent of itself if and only if $P(A) = 0$ or $P(A) = 1$. (Book, Exercise 11.1.19) -/
theorem book4_self_independent {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : FinProb Ω)
    (A : Finset Ω) : S.Indep A A ↔ S.P A = 0 ∨ S.P A = 1 := by
  hint (hidden := true) "$A \\cap A = A$, so independence says $P(A) = P(A)^2$, i.e. $P(A)(P(A) - 1) = 0$."
  hint (hidden := true) "`Finset.inter_self`, then `mul_eq_zero` on $P(A)(P(A) - 1) = 0$."
  hint (hidden := true) "Try `unfold FinProb.Indep` then `rw [Finset.inter_self]`."
  unfold FinProb.Indep
  rw [Finset.inter_self]
  constructor
  · intro h
    have : S.P A * (S.P A - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · left
      exact h0
    · right
      linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

/-!
# On paper
Since $A \cap A = A$, the event $A$ is independent of itself exactly when $P(A) = P(A)^2$, that is, $P(A)\,(P(A) - 1) = 0$. A product of reals is zero exactly when one factor is, so this holds if and only if $P(A) = 0$ or $P(A) = 1$.
-/
