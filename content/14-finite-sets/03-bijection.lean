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
id: finite-sets.bijection
title: Size via a bijection
new_theorems: Fintype.card_of_bijective
goal_form: intro hf
---

# Intro

**Definition.** A set `X` has size `n` if there is a bijection `[n] → X`: it counts off the
elements of `X`. Lean's version of “bijections preserve size”:

```
Fintype.card_of_bijective : Function.Bijective f → Fintype.card α = Fintype.card β
```
-/

/-- If $f : [n] \to \alpha$ is a bijection then $|\alpha| = n$. -/
theorem finite_sets_bijection {α : Type} [Fintype α] (n : ℕ) (f : Fin n → α) :
    Function.Bijective f → Fintype.card α = n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint "What does the bijection `hf` tell you about sizes?"
  hint (hidden := true) "Record `Fintype.card_of_bijective hf` with `have`."
  hint (hidden := true) "Try `have h := Fintype.card_of_bijective hf`."
  have h := Fintype.card_of_bijective hf
  hint "Can you simplify the left side of `h`?"
  hint (hidden := true) "`Fintype.card_fin` says `Fintype.card (Fin n) = n`."
  hint (hidden := true) "Try `rw [Fintype.card_fin] at h`."
  rw [Fintype.card_fin] at h
  hint "Compare `h` with the goal."
  hint (hidden := true) "`h` is the goal backwards. Try `exact h.symm`."
  exact h.symm

/-!
# On paper
Since $f : [n] \to \alpha$ is a bijection, $\alpha$ and $[n]$ have the same size: $|\alpha| = |[n]|$. And $|[n]| = n$. Hence $|\alpha| = n$.
-/
