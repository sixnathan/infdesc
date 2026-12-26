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
id: gym-book-1.square-less-than-self
title: "Numbers larger than their square"
difficulty: 2
tags: sets reals
needs: sets numbers
---
-/

/-- $\{x \in \mathbb{R} \mid x^2 < x\} = (0, 1)$. (Book, Exercise 2.1.17) -/
theorem book1_square_less_than_self : {x : ℝ | x ^ 2 < x} = Set.Ioo 0 1 := by
  hint (hidden := true) "($\\subseteq$) $x > x^2 ≥ 0$, and dividing $x^2 < x$ by $x > 0$ gives $x < 1$. ($\\supseteq$) $0 < x < 1$ gives $x \\cdot x < x \\cdot 1$."
  hint (hidden := true) "`nlinarith` handles each inequality; give it `sq_nonneg x` for $x > 0$."
  hint (hidden := true) "Try `ext x`, then `constructor`."
  ext x
  constructor
  · intro h
    have h' : x ^ 2 < x := h
    have h0 : 0 < x := by nlinarith [sq_nonneg x]
    exact ⟨h0, by nlinarith⟩
  · rintro ⟨h0, h1⟩
    show x ^ 2 < x
    nlinarith

/-!
# On paper
We prove both inclusions.

($\subseteq$) Let $x^2 < x$. Since $x^2 \ge 0$, $x > 0$. Dividing $x^2 < x$ by $x > 0$ gives $x < 1$. So $x \in (0, 1)$.

($\supseteq$) Let $0 < x < 1$. Multiplying $x < 1$ by $x > 0$ gives $x^2 < x$.
-/
