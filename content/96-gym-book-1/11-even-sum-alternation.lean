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
id: gym-book-1.even-sum-alternation
title: "Quantifier order and even sums"
difficulty: 2
tags: logic quantifiers parity
needs: numbers
---
-/

/-- Let $p(x, y)$ be '$x + y$ is even'. Then $\forall x \in \mathbb{Z}, \exists y \in \mathbb{Z}, p(x, y)$ is true, and $\exists y \in \mathbb{Z}, \forall x \in \mathbb{Z}, p(x, y)$ is false. (Book, Exercise 1.2.32) -/
theorem book1_even_sum_alternation : (∀ x : ℤ, ∃ y : ℤ, Even (x + y)) ∧ ¬ ∃ y : ℤ, ∀ x : ℤ, Even (x + y) := by
  hint (hidden := true) "For the first part, $y$ may depend on $x$: take $y = x$. For the second, a fixed $y$ fails for $x = 1 - y$."
  hint (hidden := true) "`Even n` means `∃ r, n = r + r`; `omega` shows $1$ is not of that form."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro x
    exact ⟨x, x, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨r, hr⟩ := hy (1 - y)
    omega

/-!
# On paper
First, let $x \in \mathbb{Z}$ and take $y = x$: then $x + y = 2x$ is even.

Second, suppose for contradiction that some $y \in \mathbb{Z}$ makes $x + y$ even for every integer $x$. Taking $x = 1 - y$ gives that $1$ is even, which is false.

The difference is in the order of quantifiers: in the first statement $y$ may be chosen after $x$, in the second one $y$ must work for every $x$ at once.
-/
