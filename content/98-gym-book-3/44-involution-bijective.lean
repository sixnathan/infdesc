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
id: gym-book-3.involution-bijective
title: "Involutions are bijections"
difficulty: 1
tags: bijective involutions
needs: injections
goal_form: intro hh
---
-/

/-- Every involution $h : X \to X$ (that is, $h(h(x)) = x$ for all $x$) is a bijection. (Book, Exercise 8.2.8) -/
theorem book3_involution_bijective {X : Type} (h : X → X) :
    (∀ x, h (h x) = x) → Function.Bijective h := by
  hint (hidden := true) "Try `intro hh`."
  intro hh
  hint (hidden := true) "$h$ is its own inverse. Injective: apply $h$ to $h(x) = h(y)$. Surjective: $y = h(h(y))$."
  hint (hidden := true) "For injectivity rewrite `x` as `h (h x)` with `← hh x`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro x y hxy
    rw [← hh x, ← hh y, hxy]
  · intro y
    exact ⟨h y, hh y⟩

/-!
# On paper
If $h(x) = h(y)$ then $x = h(h(x)) = h(h(y)) = y$, so $h$ is injective. For any $y$, $h(h(y)) = y$, so $y$ is in the image
of $h$, and $h$ is surjective. Hence $h$ is a bijection (indeed its own inverse).
-/
