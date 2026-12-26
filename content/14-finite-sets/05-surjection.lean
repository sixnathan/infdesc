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
id: finite-sets.surjection
title: Surjections can only shrink
new_theorems: Fintype.card_le_of_surjective
goal_form: intro hf
---

# Intro

A surjection hits every element of `Y`. Picking one preimage of each gives `|Y|` different elements
of `X`:

```
Fintype.card_le_of_surjective (f : α → β) (hf : Function.Surjective f) :
  Fintype.card β ≤ Fintype.card α
```

The inequality points the other way from the injective version.
-/

/-- If there is a surjection $[m] \to [n]$, then $n \le m$. -/
theorem finite_sets_surjection (m n : ℕ) (f : Fin m → Fin n) :
    Function.Surjective f → n ≤ m := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint "This is much like the last level."
  hint (hidden := true) "Compare sizes, then rewrite with `Fintype.card_fin`."
  hint (hidden := true) "Try `have h := Fintype.card_le_of_surjective f hf`, then
    `rw [Fintype.card_fin, Fintype.card_fin] at h` and `exact h`."
  have h := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-!
# Conclusion

Injection: `|X| ≤ |Y|`. Surjection: `|X| ≥ |Y|`. So a bijection gives `|X| = |Y|`.

# On paper
A surjection between finite sets cannot have a bigger codomain than domain: choosing for each element of $[n]$ one preimage under $f$ gives an injection $[n] \to [m]$. Hence $|[n]| \le |[m]|$, and since $|[m]| = m$ and $|[n]| = n$, this says $n \le m$.
-/
