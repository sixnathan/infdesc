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
id: gym-book-4.conditioning-can-lower
title: "Conditioning can raise or lower a probability"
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

/-- $P(A \mid B) \ge P(A)$ holds for some events $A, B$ with $P(B) > 0$, and fails for others. (Book, Exercise 11.E.8) -/
theorem book4_conditioning_can_lower :
    (∃ (S : FinProb Bool) (A B : Finset Bool), 0 < S.P B ∧ S.cond A B ≥ S.P A) ∧
    (∃ (S : FinProb Bool) (A B : Finset Bool), 0 < S.P B ∧ S.cond A B < S.P A) := by
  hint (hidden := true) "Use a fair coin. Conditioning on $A$ itself gives $1 \\ge \\frac12$; conditioning $\\{\\mathsf{t}\\}$ on $\\{\\mathsf{f}\\}$ gives $0 < \\frac12$."
  hint (hidden := true) "The fair coin is `⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩`; `norm_num [FinProb.cond, FinProb.P]` evaluates the probabilities."
  hint (hidden := true) "Try `constructor`, then `refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩, {true}, {true}, ?_, ?_⟩`."
  constructor
  · refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩, {true}, {true}, ?_, ?_⟩
    · simp [FinProb.P]
    · norm_num [FinProb.cond, FinProb.P]
  · refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩, {true}, {false}, ?_, ?_⟩
    · simp [FinProb.P]
    · norm_num [FinProb.cond, FinProb.P]

/-!
# On paper
Sometimes. Flip a fair coin, $\Omega = \{\mathsf{t}, \mathsf{f}\}$ with both weights $\frac12$. With $A = B = \{\mathsf{t}\}$ we get $P(A \mid B) = \frac{1/2}{1/2} = 1 \ge \frac12 = P(A)$. With $A = \{\mathsf{t}\}$ and $B = \{\mathsf{f}\}$ the events are disjoint, so $P(A \mid B) = 0 < \frac12 = P(A)$. In both cases $P(B) = \frac12 > 0$.
-/
