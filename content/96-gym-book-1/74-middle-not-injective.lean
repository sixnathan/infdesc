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
id: gym-book-1.middle-not-injective
title: "Injective composite, non-injective middle"
difficulty: 2
tags: injective counterexample
needs: injections
---
-/

/-- It is false that whenever $h \circ g \circ f$ is injective, $g$ is injective. (Book, Exercise 3.E.35; here with $f, g, h : \mathbb{N} \to \mathbb{N}$) -/
theorem book1_middle_not_injective : ¬ ∀ f g h : ℕ → ℕ, Function.Injective (h ∘ g ∘ f) → Function.Injective g := by
  hint (hidden := true) "Let $f(n) = 2n$, $g(n) = \\lfloor n/2 \\rfloor$, $h = \\mathrm{id}$: then $h \\circ g \\circ f = \\mathrm{id}$, but $g(0) = g(1)$."
  hint (hidden := true) "`omega` understands `n / 2` on `ℕ`, both for injectivity of the composite and for $0 \\ne 1$."
  hint (hidden := true) "Try `intro H`."
  intro H
  have hinj : Function.Injective ((id : ℕ → ℕ) ∘ (fun n ↦ n / 2) ∘ (fun n ↦ 2 * n)) := by
    intro a b hab
    simp only [Function.comp_apply, id] at hab
    omega
  have h01 := H (fun n ↦ 2 * n) (fun n ↦ n / 2) id hinj (show (0 : ℕ) / 2 = 1 / 2 by norm_num)
  omega

/-!
# On paper
Take $f(n) = 2n$, $g(n) = \lfloor n/2 \rfloor$ and $h = \mathrm{id}$ on $\mathbb{N}$. Then $h(g(f(n))) = \lfloor 2n/2 \rfloor = n$, so $h \circ g \circ f$ is the identity, which is injective. But $g(0) = 0 = g(1)$, so $g$ is not injective. (What is true: $f$ must be injective.)
-/
