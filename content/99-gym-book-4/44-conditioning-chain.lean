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
id: gym-book-4.conditioning-chain
title: "Conditional probabilities do not chain"
difficulty: 2
tags: probability
needs: probability
---

# Intro

A finite probability space `S : FinProb Ω` gives each outcome a weight $p(\omega) \ge 0$, summing to $1$; `S.P A` $= \sum_{\omega \in A} p(\omega)$. (The book allows countable $\Omega$.) `S.cond A B` is $P(A \mid B)$. The answer is "sometimes"; we give both cases.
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

/-- For events with $P(B), P(C) > 0$, the equation $P(A \mid B)\,P(B \mid C) = P(A \mid C)$ holds in some cases and fails in others. (Book, Exercise 11.E.10) -/
theorem book4_conditioning_chain :
    (∃ (S : FinProb Bool) (A B C : Finset Bool), 0 < S.P B ∧ 0 < S.P C ∧
      S.cond A B * S.cond B C = S.cond A C) ∧
    (∃ (S : FinProb Bool) (A B C : Finset Bool), 0 < S.P B ∧ 0 < S.P C ∧
      S.cond A B * S.cond B C ≠ S.cond A C) := by
  hint (hidden := true) "Fair coin. If $A = B = C$ every factor is $1$. For a failure take $A = \\{\\mathsf{t}\\}$, $B = \\Omega$, $C = \\{\\mathsf{f}\\}$: the left side is $\\frac12 \\cdot 1$, the right side $0$."
  hint (hidden := true) "The fair coin is `⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩`; `Finset.univ` is $\\Omega$; `norm_num [FinProb.cond, FinProb.P]` computes."
  hint (hidden := true) "Try `constructor`, then `refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩, {true}, {true}, {true}, ?_, ?_, ?_⟩`."
  constructor
  · refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩, {true}, {true}, {true}, ?_, ?_, ?_⟩
    · simp [FinProb.P]
    · simp [FinProb.P]
    · norm_num [FinProb.cond, FinProb.P]
  · refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩, {true}, Finset.univ, {false}, ?_, ?_, ?_⟩
    · simp [FinProb.P]
    · simp [FinProb.P]
    · norm_num [FinProb.cond, FinProb.P]

/-!
# On paper
Sometimes. Flip a fair coin. If $A = B = C = \{\mathsf{t}\}$, every conditional probability is $1$, so $1 \cdot 1 = 1$ holds. Now let $A = \{\mathsf{t}\}$, $B = \Omega$ and $C = \{\mathsf{f}\}$, so $P(B) = 1$ and $P(C) = \frac12$. Then $P(A \mid B) = \frac12$ and $P(B \mid C) = 1$, so the left side is $\frac12$; but $A \cap C = \varnothing$, so $P(A \mid C) = 0$. The equation fails.
-/
