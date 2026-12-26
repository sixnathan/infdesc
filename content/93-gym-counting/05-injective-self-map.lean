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
id: gym-counting.injective-self-map
title: Injective means bijective
difficulty: 2
tags: finite-sets bijection
needs: finite-sets
blocked_theorems: Finite.injective_iff_surjective Finite.surjective_of_injective Finite.injective_iff_bijective
goal_form: intro hf
---
-/

/-- An injective function $f : [n] \to [n]$ is surjective. -/
theorem gym_injective_self_map (n : ℕ) (f : Fin n → Fin n) :
    Function.Injective f → Function.Surjective f := by
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint (hidden := true) "The image of $f$ has $n$ elements and lies inside $[n]$, which has $n$ elements; so it is all of $[n]$. Two library facts: `Finset.card_image_of_injective s hf : (s.image f).card = s.card` and `Finset.eq_of_subset_of_card_le : s ⊆ t → t.card ≤ s.card → s = t`."
  hint (hidden := true) "Show `Finset.univ.image f = Finset.univ`; then `y ∈ Finset.univ.image f` for every `y`, and `simp` turns that into `∃ a, f a = y`."
  hint (hidden := true) "Try `have h1 : (Finset.univ.image f).card = n := by rw [Finset.card_image_of_injective _ hf]; simp`."
  have h1 : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  have h2 : Finset.univ.image f = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h1])
  intro y
  have hy : y ∈ Finset.univ.image f := by
    rw [h2]
    simp
  simp at hy
  exact hy

/-!
# On paper
Since $f$ is injective, its image $f([n])$ has exactly $n$ elements. It is a subset of $[n]$, which
also has $n$ elements, and a subset of a finite set with the same number of elements is the whole
set. So $f([n]) = [n]$: $f$ is surjective.
-/
