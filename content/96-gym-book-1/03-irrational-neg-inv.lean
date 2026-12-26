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
id: gym-book-1.irrational-neg-inv
title: "Negatives and reciprocals of irrationals"
difficulty: 2
tags: logic contradiction irrationality
needs: numbers
goal_form: intro hx
---

# Intro

`IsIrrational x` means `∀ q : ℚ, x ≠ q`: $x$ equals no rational number. `(q : ℝ)`, shown `↑q`, is `q` as a real; `push_cast` moves casts inwards.
-/

/-- A real number is irrational if it is not equal to any rational number. -/
def IsIrrational (x : ℝ) : Prop := ∀ q : ℚ, x ≠ q

/-- If $x \in \mathbb{R}$ is irrational, then $-x$ and $\frac{1}{x}$ are irrational. (Book, Exercise 1.1.38) -/
theorem book1_irrational_neg_inv (x : ℝ) :
    IsIrrational x → IsIrrational (-x) ∧ IsIrrational (1 / x) := by
  hint (hidden := true) "Try `intro hx`."
  intro hx
  hint (hidden := true) "Each part by contradiction: if $-x = q$ then $x = -q$; if $\\frac1x = q$ then $x = \\frac1q$, both rational."
  hint (hidden := true) "`Rat.cast_neg`, `Rat.cast_div`, `Rat.cast_one` and `one_div_one_div` rewrite the casts; note that $\\frac{1}{1/x} = x$ even when $x = 0$ in Lean."
  hint (hidden := true) "Try `constructor`, then `intro q hq` and `apply hx (-q)`."
  constructor
  · intro q hq
    apply hx (-q)
    rw [Rat.cast_neg]
    linarith
  · intro q hq
    apply hx (1 / q)
    rw [Rat.cast_div, Rat.cast_one, ← hq, one_div_one_div]

/-!
# On paper
Suppose $-x = q$ for some $q \in \mathbb{Q}$. Then $x = -q$, and $-q$ is rational, contradicting the irrationality of $x$. So $-x$ is irrational.

Suppose $\frac1x = q$ with $q \in \mathbb{Q}$. Note $x \neq 0$, since $0$ is rational; so $q \ne 0$ and $x = \frac{1}{1/x} = \frac1q$, which is rational, again a contradiction. Hence $\frac1x$ is irrational. (In Lean, $1/0 = 0$, and the identity $\frac{1}{1/x} = x$ holds for every $x$, so no case split is needed there.)
-/
