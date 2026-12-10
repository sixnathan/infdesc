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
---

# Intro

Here is the book's definition of size: a set `X` has size `n` if there is a bijection
`[n] → X`. The bijection pairs each of `0, 1, …, n - 1` with exactly one element of `X`, so
the elements of `X` can be counted off.

Lean's version of "bijections preserve size" is

    Fintype.card_of_bijective : Function.Bijective f → Fintype.card α = Fintype.card β

for `f : α → β`. Below `f : Fin n → α` is a bijection, and you must show `α` has `n` elements.
-/

/-- If $f : [n] \to \alpha$ is a bijection then $|\alpha| = n$. -/
theorem finite_sets_bijection {α : Type} [Fintype α] (n : ℕ) (f : Fin n → α)
    (hf : Function.Bijective f) : Fintype.card α = n := by
  hint "What does the bijection `hf` tell you about sizes?"
  hint (hidden := true) "`Fintype.card_of_bijective hf : Fintype.card (Fin n) = Fintype.card α`.
    Record it with `have`."
  hint (hidden := true) "Try `have h := Fintype.card_of_bijective hf`."
  have h := Fintype.card_of_bijective hf
  hint "`h : Fintype.card (Fin n) = Fintype.card α`. Can you simplify its left side?"
  hint (hidden := true) "`Fintype.card_fin` says `Fintype.card (Fin n) = n`."
  hint (hidden := true) "Try `rw [Fintype.card_fin] at h`."
  rw [Fintype.card_fin] at h
  hint "Compare `h` with the goal."
  hint (hidden := true) "`h` is the goal with its two sides swapped. Try `exact h.symm`."
  exact h.symm

/-!
# Conclusion

`h.symm` turns `a = b` into `b = a`. You have just shown that the size of a finite set is well
defined by its bijections with `Fin n`, as in the book.
-/
