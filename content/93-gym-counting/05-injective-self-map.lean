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
difficulty: 1
tags: cardinality bijection
---
-/

/-- An injective function $f : [n] \to [n]$ is surjective. -/
theorem gym_injective_self_map (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) :
    Function.Surjective f := by
  hint (hidden := true) "For a map from a finite set to itself, injective and surjective are the same thing."
  hint (hidden := true) "`Finite.injective_iff_surjective` says exactly that."
  hint (hidden := true) "Try `exact Finite.injective_iff_surjective.mp hf`."
  exact Finite.injective_iff_surjective.mp hf

/-!
# On paper
Since $f$ is injective, its image $f([n])$ has exactly $n$ elements. It is a subset of $[n]$, which
also has $n$ elements, and a subset of a finite set with the same number of elements is the whole
set. So $f([n]) = [n]$: $f$ is surjective.
-/
