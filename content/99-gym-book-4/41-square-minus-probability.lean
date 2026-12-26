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
id: gym-book-4.square-minus-probability
title: "An impossible equation for a probability"
difficulty: 2
tags: probability
needs: probability
---

# Intro

A finite probability space `S : FinProb Ω` gives each outcome a weight $p(\omega) \ge 0$, summing to $1$; `S.P A` $= \sum_{\omega \in A} p(\omega)$. (The book allows countable $\Omega$.)
-/

/-- A finite probability space on `Ω`: a weight `p ω ≥ 0` for each outcome, summing to `1`. -/
structure FinProb (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1

/-- The probability of an event: the total weight of its outcomes. -/
noncomputable def FinProb.P {Ω : Type} [Fintype Ω] (S : FinProb Ω) (A : Finset Ω) : ℝ :=
  ∑ ω ∈ A, S.p ω

/-- For every event $A$: $P(A)^2 - P(A) \ne 2$. (Book, Exercise 11.E.7) -/
theorem book4_square_minus_probability {Ω : Type} [Fintype Ω] (S : FinProb Ω) (A : Finset Ω) :
    S.P A ^ 2 - S.P A ≠ 2 := by
  hint (hidden := true) "$0 \\le P(A) \\le 1$, and on $[0, 1]$ the quantity $t^2 - t = t(t - 1)$ is at most $0$."
  hint (hidden := true) "`Finset.sum_nonneg` gives $P(A) \\ge 0$; `Finset.sum_le_sum_of_subset_of_nonneg` with `Finset.subset_univ A` and `S.total` gives $P(A) \\le 1$. Then `nlinarith`."
  hint (hidden := true) "Try `have h0 : 0 ≤ S.P A := Finset.sum_nonneg (fun ω _ => S.nonneg ω)`."
  have h0 : 0 ≤ S.P A := Finset.sum_nonneg (fun ω _ => S.nonneg ω)
  have h1 : S.P A ≤ 1 := by
    rw [← S.total]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun ω _ _ => S.nonneg ω)
  intro h
  nlinarith

/-!
# On paper
Let $t = P(A)$. The weights are non-negative, so $t \ge 0$, and $t$ is at most the total weight of $\Omega$, which is $1$. Then $t^2 - t = t(t - 1) \le 0$, as $t \ge 0$ and $t - 1 \le 0$. So $t^2 - t$ can never equal $2$: the conclusion is never true.
-/
