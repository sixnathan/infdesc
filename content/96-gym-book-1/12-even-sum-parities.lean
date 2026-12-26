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
id: gym-book-1.even-sum-parities
title: "An even sum"
difficulty: 2
tags: logic cases disjunction parity
needs: numbers
goal_form: intro h
---
-/

/-- If two integers sum to an even number, then either both are even or both are odd. (Book, Exercise 1.3.23) -/
theorem book1_even_sum_parities (a b : ℤ) :
    Even (a + b) → (Even a ∧ Even b) ∨ (Odd a ∧ Odd b) := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Split on the parity of $a$; then $b = (a + b) - a$ has the same parity."
  hint (hidden := true) "`Int.even_or_odd a` gives the two cases; `omega` checks the witnesses."
  hint (hidden := true) "Try `obtain ⟨r, hr⟩ := h`."
  obtain ⟨r, hr⟩ := h
  rcases Int.even_or_odd a with ⟨s, hs⟩ | ⟨s, hs⟩
  · left
    exact ⟨⟨s, hs⟩, ⟨r - s, by omega⟩⟩
  · right
    exact ⟨⟨s, hs⟩, ⟨r - s - 1, by omega⟩⟩

/-!
# On paper
Let $a + b = 2r$. The book suggests proving $p \vee q$ by assuming $\neg p$ and proving $q$; here a case split on $a$ is just as direct.

If $a$ is even, $a = 2s$, then $b = 2r - 2s = 2(r - s)$ is even, so both are even.

If $a$ is odd, $a = 2s + 1$, then $b = 2r - 2s - 1 = 2(r - s - 1) + 1$ is odd, so both are odd.
-/
