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
id: finite-sets.injection
title: Injections can only grow
new_theorems: Fintype.card_le_of_injective
goal_form: intro hf
---

# Intro

An injection sends distinct elements to distinct elements, so its codomain is at least as big:

```
Fintype.card_le_of_injective (f : α → β) (hf : Function.Injective f) :
  Fintype.card α ≤ Fintype.card β
```
-/

/-- If there is an injection $[m] \to [n]$, then $m \le n$. -/
theorem finite_sets_injection (m n : ℕ) (f : Fin m → Fin n) :
    Function.Injective f → m ≤ n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint "What does the injection tell you about sizes?"
  hint (hidden := true) "Record `Fintype.card_le_of_injective f hf` with `have`."
  hint (hidden := true) "Try `have h := Fintype.card_le_of_injective f hf`."
  have h := Fintype.card_le_of_injective f hf
  hint "Now turn both sizes in `h` into numbers."
  hint (hidden := true) "Rewrite both with `Fintype.card_fin`."
  hint (hidden := true) "Try `rw [Fintype.card_fin, Fintype.card_fin] at h`, then `exact h`."
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-!
# On paper
An injection between finite sets cannot have a bigger domain than codomain: from the injection $f$ we get $|[m]| \le |[n]|$. Since $|[m]| = m$ and $|[n]| = n$, this says $m \le n$.
-/
