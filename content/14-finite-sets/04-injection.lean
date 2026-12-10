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
---

# Intro

If `f : X → Y` is injective, distinct elements of `X` go to distinct elements of `Y`, so `Y` has
at least as many elements as `X`:

    Fintype.card_le_of_injective (f : α → β) (hf : Function.Injective f) :
      Fintype.card α ≤ Fintype.card β

Use it to prove: if there is an injection `Fin m → Fin n`, then `m ≤ n`.
-/

/-- If there is an injection $[m] \to [n]$, then $m \le n$. -/
theorem finite_sets_injection (m n : ℕ) (f : Fin m → Fin n) (hf : Function.Injective f) :
    m ≤ n := by
  hint "What does the injection tell you about sizes?"
  hint (hidden := true) "`Fintype.card_le_of_injective f hf : Fintype.card (Fin m) ≤
    Fintype.card (Fin n)`. Record it with `have`."
  hint (hidden := true) "Try `have h := Fintype.card_le_of_injective f hf`."
  have h := Fintype.card_le_of_injective f hf
  hint "Now turn both sizes in `h` into numbers."
  hint (hidden := true) "Rewrite both with `Fintype.card_fin`."
  hint (hidden := true) "Try `rw [Fintype.card_fin, Fintype.card_fin] at h`, then `exact h`."
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-!
# Conclusion

The same reasoning works for any finite sets: an injection `X → Y` gives `|X| ≤ |Y|`.
-/
