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
id: finite-sets.fin
title: The standard finite sets
new_definitions: Fin Fintype.card
new_theorems: Fintype.card_fin
disabled_tactics: simp norm_num
---

# Intro

The book measures sets against `[n] = {1, 2, …, n}`. Lean uses `Fin n`, the natural numbers below
`n`: the same idea, counted from zero. For a finite type `α`, `Fintype.card α` is its number of
elements.

```
Fintype.card_fin n : Fintype.card (Fin n) = n
```
-/

/-- The standard set with $n$ elements has $n$ elements. -/
theorem finite_sets_fin (n : ℕ) : Fintype.card (Fin n) = n := by
  hint "Is there a theorem in your inventory that says exactly this?"
  hint (hidden := true) "It's `Fintype.card_fin`, applied to `n`."
  hint (hidden := true) "Try `exact Fintype.card_fin n`."
  exact Fintype.card_fin n

/-!
# On paper
The identity function $[n] \to [n]$ is a bijection, so by definition $[n]$ has size $n$.
-/
