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
id: gym-logic.drinker
title: The drinker paradox
difficulty: 3
tags: logic quantifiers cases
---
-/

/-- In a nonempty set $X$, for any property $P$ there is an $x$ such that if $P(x)$ then $P(y)$ for every $y \in X$. -/
theorem gym_drinker {X : Type} (x₀ : X) (P : X → Prop) : ∃ x, P x → ∀ y, P y := by
  hint (hidden := true) "Split into cases on whether every $y$ satisfies $P$. If not, pick a $y$ that fails: the implication is then vacuous."
  hint (hidden := true) "Try `by_cases h : ∀ y, P y`."
  by_cases h : ∀ y, P y
  · hint (hidden := true) "In this case any element works, for instance `x₀`."
    use x₀
    intro _
    exact h
  · push Not at h
    obtain ⟨y, hy⟩ := h
    use y
    intro hy'
    exact absurd hy' hy

/-!
# On paper
Either every $y \in X$ satisfies $P$, or not. In the first case take $x = x_0$ (here we use that
$X$ is nonempty): the conclusion $\forall y,\ P(y)$ holds, so the implication holds. In the second
case some $y$ has $\neg P(y)$; take $x = y$. The hypothesis $P(x)$ is false, so the implication
holds vacuously. In a pub, there is someone such that if they drink, everybody drinks.
-/
