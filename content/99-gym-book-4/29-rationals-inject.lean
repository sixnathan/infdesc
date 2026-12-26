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
id: gym-book-4.rationals-inject
title: "Room for ℕ means room for ℚ"
difficulty: 1
tags: countability injective
needs: countable
goal_form: intro hf
---
-/

/-- If there is an injection $\mathbb{N} \to X$, then there is an injection $\mathbb{Q} \to X$. (Book, Exercise 10.E.47) -/
theorem book4_rationals_inject (α : Type) (f : ℕ → α) :
    Function.Injective f → ∃ g : ℚ → α, Function.Injective g := by
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint (hidden := true) "$\\mathbb{Q}$ is countable, so it injects into $\\mathbb{N}$; compose with $f$."
  hint (hidden := true) "`Countable.exists_injective_nat ℚ` and `Function.Injective.comp`."
  hint (hidden := true) "Try `obtain ⟨e, he⟩ := Countable.exists_injective_nat ℚ`."
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ℚ
  exact ⟨f ∘ e, hf.comp he⟩

/-!
# On paper
The rationals are countable, so there is an injection $e : \mathbb{Q} \to \mathbb{N}$. A composite of injections is injective, so $f \circ e : \mathbb{Q} \to X$ is an injection. Hence the conclusion always holds.
-/
