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
id: gym-book-2.relation-not-function
title: Not every relation is a function
difficulty: 1
tags: relations functions true-false
---
-/

/-- True or false: for all sets $X$, the graph of a relation on $X$ is the graph of a function $X \to X$. False. (Book, Exercise 5.E.21) -/
theorem gym_book2_relation_not_function :
    ¬ ∀ (X : Type) (R : X → X → Prop), ∃ f : X → X, ∀ x y, R x y ↔ f x = y := by
  hint (hidden := true) "A function relates every input to something; the empty relation on $\\mathbb{N}$ relates nothing."
  hint (hidden := true) "Try `intro h` and then `obtain ⟨f, hf⟩ := h ℕ (fun _ _ => False)`."
  intro h
  obtain ⟨f, hf⟩ := h ℕ (fun _ _ => False)
  exact (hf 0 (f 0)).2 rfl

/-!
# On paper
False. Let $R$ be the empty relation on $\mathbb{N}$. If $\mathrm{Gr}(R) = \mathrm{Gr}(f)$ for some $f : \mathbb{N} \to \mathbb{N}$, then $(0, f(0)) \in \mathrm{Gr}(f) = \mathrm{Gr}(R) = \varnothing$, a contradiction.
-/
