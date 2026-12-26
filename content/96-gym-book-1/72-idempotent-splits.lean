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
id: gym-book-1.idempotent-splits
title: "Idempotents split"
difficulty: 2
tags: functions composition
needs: cardinality
goal_form: intro he
---

# Intro

For `S : Set X`, elements of the type `S` are pairs `⟨x, h⟩` with `h : x ∈ S`; `Subtype.val` takes the `x`, and `Subtype.ext` proves two such pairs equal from their values.
-/

/-- Let $e : X \to X$ with $e \circ e = e$. Then there are a set $Y$ and functions $f : X \to Y$, $g : Y \to X$ with $g \circ f = e$ and $f \circ g = \mathrm{id}_Y$. (Book, Exercise 3.E.28) -/
theorem book1_idempotent_splits {X : Type} (e : X → X) :
    e ∘ e = e → ∃ (Y : Type) (f : X → Y) (g : Y → X), g ∘ f = e ∧ f ∘ g = id := by
  hint (hidden := true) "Try `intro he`."
  intro he
  hint (hidden := true) "Take $Y = e[X]$, $f(x) = e(x)$ and $g$ the inclusion. On $Y$, $e$ is the identity because $e(e(x)) = e(x)$."
  hint (hidden := true) "After `funext y` and `obtain ⟨y, x, rfl⟩ := y`, use `Subtype.ext` and `congrFun he x`."
  hint (hidden := true) "Try `refine ⟨Set.range e, fun x ↦ ⟨e x, x, rfl⟩, Subtype.val, rfl, ?_⟩`."
  refine ⟨Set.range e, fun x ↦ ⟨e x, x, rfl⟩, Subtype.val, rfl, ?_⟩
  funext y
  obtain ⟨y, x, rfl⟩ := y
  apply Subtype.ext
  exact congrFun he x

/-!
# On paper
Let $Y = e[X]$, $f : X \to Y$ with $f(x) = e(x)$, and $g : Y \to X$ the inclusion. Then $g(f(x)) = e(x)$, so $g \circ f = e$. For $y \in Y$, write $y = e(x)$; then $f(g(y)) = e(e(x)) = e(x) = y$, using $e \circ e = e$. So $f \circ g = \mathrm{id}_Y$.
-/
