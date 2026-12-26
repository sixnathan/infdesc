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
id: injections.right-inverse
title: Right inverses
new_theorems: Function.RightInverse.surjective
disabled_theorems: Function.RightInverse.surjective
new_definitions: Function.RightInverse
blocked_theorems: Function.LeftInverse.surjective Function.HasRightInverse.surjective
disabled_tactics: tauto
goal_form: intro hg
---

# Intro

**Definition.** Let $f \colon X \to Y$ and $g \colon Y \to X$. Then $g$ is a *right inverse* of
$f$ if $f \circ g = \mathrm{id}_Y$:
$$\forall y \in Y,\ f(g(y)) = y$$
Doing $g$ and then $f$ changes nothing. One-sided inverses need not work the other way round: on
$\mathbb{N}$, $g(n) = n + 1$ is a right inverse of $f(n) = n - 1$ (with $0 - 1 = 0$), but
$g(f(0)) = 1$. Lean writes `Function.RightInverse g f`.

Lean puts `g` first in both `LeftInverse g f` and `RightInverse g f`.
-/

/-- If $f$ has a right inverse, then $f$ is surjective. -/
theorem injections_right_inverse {X Y : Type} (f : X → Y) (g : Y → X) :
    Function.RightInverse g f → Function.Surjective f := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hg`."
  intro hg
  hint "Take an arbitrary `y`."
  hint (hidden := true) "Try `intro y`."
  intro y
  hint "Which input does `g` suggest?"
  hint (hidden := true) "`hg y : f (g y) = y`."
  hint (hidden := true) "Try `use g y`, then `exact hg y`."
  use g y
  exact hg y

/-!
# On paper

Let $y \in Y$ and put $x = g(y) \in X$. Since $g$ is a right inverse of $f$, $f(x) = f(g(y)) = y$. Hence every element of $Y$ is an output of $f$, so $f$ is surjective.
-/
