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
id: gym-logic.surjective-iff-cancel
title: Surjective means right-cancellable
difficulty: 3
tags: functions surjective composition
---

# Intro

Here the test functions $g, h : Y \to \mathrm{Prop}$ assign a truth value to each element of $Y$;
think of them as functions into $\{\text{true}, \text{false}\}$.
-/

/-- $f : X \to Y$ is surjective if and only if for all $g, h : Y \to \{\text{true}, \text{false}\}$, $g \circ f = h \circ f$ implies $g = h$. -/
theorem gym_surjective_iff_cancel {X Y : Type} (f : X → Y) :
    Function.Surjective f ↔ ∀ g h : Y → Prop, g ∘ f = h ∘ f → g = h := by
  hint (hidden := true) "($\\Leftarrow$) Take $g(y) =$ \"$y$ is a value of $f$\" and $h(y) =$ true. They agree on every $f(x)$, so they agree everywhere."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro hf g h hgh
    funext y
    obtain ⟨x, rfl⟩ := hf y
    exact congrFun hgh x
  · intro hc y
    have key : (fun y => ∃ x, f x = y) = (fun _ => True) := by
      apply hc
      funext x
      hint (hidden := true) "`eq_true` turns a proof of `p` into `p = True`, and `of_eq_true` goes back."
      exact eq_true ⟨x, rfl⟩
    exact of_eq_true (congrFun key y)

/-!
# On paper
($\Rightarrow$) Suppose $f$ is surjective and $g \circ f = h \circ f$. Each $y \in Y$ is $f(x)$ for
some $x$, so $g(y) = g(f(x)) = h(f(x)) = h(y)$; hence $g = h$.

($\Leftarrow$) Let $g(y)$ be the statement "$y = f(x)$ for some $x$" and let $h(y)$ be "true". For
every $x$, $g(f(x))$ is true, so $g \circ f = h \circ f$, hence $g = h$. So $g(y)$ is true for every
$y$: $f$ is surjective.
-/
