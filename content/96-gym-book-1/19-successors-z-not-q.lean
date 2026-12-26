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
id: gym-book-1.successors-z-not-q
title: "Immediate successors"
difficulty: 2
tags: logic quantifiers integers rationals
needs: numbers
---
-/

/-- Let $p$ be $\forall x \in X, \exists y \in X, (x < y \wedge [\forall z \in X, \neg(x < z \wedge z < y)])$. Then $p$ is true for $X = \mathbb{Z}$ and false for $X = \mathbb{Q}$. (Book, Exercise 1.E.18) -/
theorem book1_successors_z_not_q : (∀ x : ℤ, ∃ y : ℤ, x < y ∧ ∀ z : ℤ, ¬(x < z ∧ z < y)) ∧
    ¬ (∀ x : ℚ, ∃ y : ℚ, x < y ∧ ∀ z : ℚ, ¬(x < z ∧ z < y)) := by
  hint (hidden := true) "In $\\mathbb{Z}$ take $y = x + 1$. In $\\mathbb{Q}$, for $x = 0$ and any $y > 0$, the number $\\frac y2$ lies strictly between."
  hint (hidden := true) "`omega` handles the integer part, `linarith` the rational part."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro x
    refine ⟨x + 1, by omega, ?_⟩
    rintro z ⟨h1, h2⟩
    omega
  · intro h
    obtain ⟨y, hxy, hz⟩ := h 0
    exact hz (y / 2) ⟨by linarith, by linarith⟩

/-!
# On paper
$\neg p$ maximally negated: $\exists x \in X, \forall y \in X, (x < y \Rightarrow \exists z \in X, x < z \wedge z < y)$.

For $X = \mathbb{Z}$: given $x$, let $y = x + 1$. Then $x < y$, and no integer $z$ satisfies $x < z < x + 1$.

For $X = \mathbb{Q}$ we prove $\neg p$ with $x = 0$: for any rational $y > 0$, $z = \frac y2$ is rational with $0 < z < y$. So no rational has an immediate successor.
-/
