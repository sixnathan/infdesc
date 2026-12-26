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
id: gym-book-4.disjoint-conditioning
title: "Conditioning on a disjoint event"
difficulty: 1
tags: probability
needs: probability
goal_form: intro h
---

# Intro

A finite probability space `S : FinProb Ω` gives each outcome a weight $p(\omega) \ge 0$, summing to $1$; `S.P A` $= \sum_{\omega \in A} p(\omega)$. (The book allows countable $\Omega$.) `S.cond A B` is $P(A \mid B)$.
-/

/-- A finite probability space on `Ω`: a weight `p ω ≥ 0` for each outcome, summing to `1`. -/
structure FinProb (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1

/-- The probability of an event: the total weight of its outcomes. -/
noncomputable def FinProb.P {Ω : Type} [Fintype Ω] (S : FinProb Ω) (A : Finset Ω) : ℝ :=
  ∑ ω ∈ A, S.p ω

/-- Conditional probability $P(A \mid B) = P(A \cap B) / P(B)$. -/
noncomputable def FinProb.cond {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : FinProb Ω)
    (A B : Finset Ω) : ℝ :=
  S.P (A ∩ B) / S.P B

/-- If $A$ and $B$ are mutually exclusive, then $P(A \mid B) = 0$. (Book, Exercise 11.E.9) -/
theorem book4_disjoint_conditioning {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : FinProb Ω) (A B : Finset Ω) :
    Disjoint A B → S.cond A B = 0 := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "$A \\cap B = \\varnothing$, and the empty event has probability $0$."
  hint (hidden := true) "`Finset.disjoint_iff_inter_eq_empty`, `Finset.sum_empty` and `zero_div`."
  hint (hidden := true) "Try `unfold FinProb.cond FinProb.P`."
  unfold FinProb.cond FinProb.P
  rw [Finset.disjoint_iff_inter_eq_empty.mp h, Finset.sum_empty, zero_div]

/-!
# On paper
Mutually exclusive means $A \cap B = \varnothing$. The empty event has probability $0$ (an empty sum of weights), so $P(A \mid B) = \dfrac{P(\varnothing)}{P(B)} = \dfrac{0}{P(B)} = 0$. This always holds (the book's hypothesis $P(B) > 0$ is not even needed).
-/
