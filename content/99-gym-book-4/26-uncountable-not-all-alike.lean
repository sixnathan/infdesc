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
id: gym-book-4.uncountable-not-all-alike
title: "Uncountable sets can differ in size"
difficulty: 3
tags: cardinality countability
needs: cardinality
---
-/

open Cardinal

/-- The statement "any two uncountable sets are in bijection" is false. (Book, Exercise 10.E.37) -/
theorem book4_uncountable_not_all_alike :
    ¬ ∀ α β : Type, Uncountable α → Uncountable β → Nonempty (α ≃ β) := by
  hint (hidden := true) "Use $\\mathcal{P}(\\mathbb{N})$ and $\\mathcal{P}(\\mathcal{P}(\\mathbb{N}))$. Both are uncountable by Cantor's theorem, and Cantor again says they are not in bijection."
  hint (hidden := true) "`not_countable_iff`, `mk_le_aleph0_iff : #α ≤ ℵ₀ ↔ Countable α`, `mk_set : #(Set α) = 2 ^ #α`, `cantor`. For the bigger set, $s \\mapsto \\{s\\}$ is injective, so `Function.Injective.countable` transfers countability."
  hint (hidden := true) "Try `intro h` then `have h1 : Uncountable (Set ℕ)`."
  intro h
  have h1 : Uncountable (Set ℕ) := by
    rw [← not_countable_iff]
    intro hc
    have hle : #(Set ℕ) ≤ ℵ₀ := mk_le_aleph0_iff.mpr hc
    have hlt : ℵ₀ < #(Set ℕ) := by
      rw [mk_set, mk_nat]
      exact cantor ℵ₀
    exact absurd hle (not_le.mpr hlt)
  have h2 : Uncountable (Set (Set ℕ)) := by
    rw [← not_countable_iff]
    intro hc
    have : Countable (Set ℕ) :=
      Function.Injective.countable (f := fun s : Set ℕ => ({s} : Set (Set ℕ)))
        (fun a b hab => Set.singleton_eq_singleton_iff.mp hab)
    exact not_countable_iff.mpr h1 this
  obtain ⟨e⟩ := h (Set ℕ) (Set (Set ℕ)) h1 h2
  have heq : #(Set ℕ) = #(Set (Set ℕ)) := mk_congr e
  have hlt : #(Set ℕ) < #(Set (Set ℕ)) := by
    rw [mk_set (α := Set ℕ)]
    exact cantor _
  exact hlt.ne heq

/-!
# On paper
Let $X = \mathcal{P}(\mathbb{N})$ and $Y = \mathcal{P}(X)$. By Cantor's theorem $|\mathbb{N}| < |X|$, so $X$ is uncountable. The map $s \mapsto \{s\}$ is an injection $X \to Y$, so if $Y$ were countable then $X$ would be too; hence $Y$ is uncountable. But Cantor's theorem also gives $|X| < |\mathcal{P}(X)| = |Y|$, so there is no bijection $X \to Y$.
-/
