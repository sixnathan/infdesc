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
id: gym-book-4.conditional-independence
title: "Conditioning changes nothing iff independent"
difficulty: 1
tags: probability
needs: probability
goal_form: intro hB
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

/-- Independent events: $P(A \cap B) = P(A)\,P(B)$. -/
def FinProb.Indep {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : FinProb Ω) (A B : Finset Ω) : Prop :=
  S.P (A ∩ B) = S.P A * S.P B

/-- If $P(B) > 0$, then $P(A \mid B) = P(A)$ if and only if $A$ and $B$ are independent. (Book, Exercise 11.1.25) -/
theorem book4_conditional_independence {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : FinProb Ω) (A B : Finset Ω) :
    0 < S.P B → (S.cond A B = S.P A ↔ S.Indep A B) := by
  hint (hidden := true) "Try `intro hB`."
  intro hB
  hint (hidden := true) "Multiply through by $P(B) \\ne 0$."
  hint (hidden := true) "`div_eq_iff hB.ne'` turns $\\frac{x}{P(B)} = P(A)$ into $x = P(A) \\cdot P(B)$."
  hint (hidden := true) "Try `unfold FinProb.cond FinProb.Indep`."
  unfold FinProb.cond FinProb.Indep
  rw [div_eq_iff hB.ne']

/-!
# On paper
Since $P(B) > 0$ we may multiply or divide by $P(B)$. So $P(A \mid B) = \dfrac{P(A \cap B)}{P(B)} = P(A)$ holds if and only if $P(A \cap B) = P(A)\,P(B)$, which is the definition of $A$ and $B$ being independent.
-/
