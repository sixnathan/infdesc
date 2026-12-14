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
id: gym-book-3.enumeration-not-unique
title: "Enumerations are not unique"
difficulty: 1
tags: combinatorics finite-sets
---

# Intro
An enumeration of an $n$-element set is a bijection from $[n]$; it suffices to look at $[n]$ itself, `Fin n`.
-/

/-- True or false: every finite set has a unique enumeration. False. (Book, Exercise 8.E.21) -/
theorem book3_enumeration_not_unique : ¬ ∀ n : ℕ, ∃! f : Fin n → Fin n, Function.Bijective f := by
  hint (hidden := true) "The two-element set has two enumerations: the identity and the swap."
  hint (hidden := true) "`Function.bijective_id` and `Fin.rev_bijective`; uniqueness would make `id = Fin.rev`, and `congrFun` at `0` is refuted by `decide`."
  hint (hidden := true) "Try `intro h`."
  intro h
  obtain ⟨f, _, hu⟩ := h 2
  have h1 := hu id Function.bijective_id
  have h2 := hu Fin.rev Fin.rev_bijective
  have : (id : Fin 2 → Fin 2) = Fin.rev := by rw [h1, h2]
  have := congrFun this 0
  exact absurd this (by decide)

/-!
# On paper
Take the two-element set $[2] = \{0, 1\}$. The identity $0 \mapsto 0, 1 \mapsto 1$ and the swap $0 \mapsto 1, 1 \mapsto 0$ are both bijections
$[2] \to [2]$, and they differ at $0$. So $[2]$ has (at least) two enumerations, and the statement is false.
-/
