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
id: gym-book-1.not-even-over-odd
title: "Not every rational is even over odd"
difficulty: 2
tags: logic negation counterexample rationals
needs: finite-sets inequalities
---
-/

/-- Not every rational number can be written as $\frac ab$ with $a \in \mathbb{Z}$ even and $b \in \mathbb{Z}$ odd. (Book, Exercise 1.3.32) -/
theorem book1_not_even_over_odd : ¬ ∀ q : ℚ, ∃ a b : ℤ, Even a ∧ Odd b ∧ q = a / b := by
  hint (hidden := true) "Counterexample: $\\frac12$. If $\\frac12 = \\frac ab$ then $b = 2a$ is even."
  hint (hidden := true) "Show $(b : ℚ) ≠ 0$ first so that `field_simp at hq` can clear the denominator, then `norm_cast` and `omega`."
  hint (hidden := true) "Try `intro h`, then `obtain ⟨a, b, ⟨r, hr⟩, ⟨s, hs⟩, hq⟩ := h (1 / 2)`."
  intro h
  obtain ⟨a, b, ⟨r, hr⟩, ⟨s, hs⟩, hq⟩ := h (1 / 2)
  have hb : (b : ℚ) ≠ 0 := by
    intro h0
    norm_cast at h0
    omega
  have h2 : (b : ℚ) = 2 * a := by
    field_simp at hq
    linarith
  norm_cast at h2
  omega

/-!
# On paper
We disprove the universal statement with the counterexample $\frac12$. Suppose $\frac12 = \frac ab$ with $a$ even and $b$ odd. Since $b$ is odd, $b \ne 0$, and clearing denominators gives $b = 2a$. Then $b$ is even, contradicting that $b$ is odd. So $\frac12$ has no such representation.
-/
