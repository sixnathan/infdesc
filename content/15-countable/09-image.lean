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
id: countable.image
title: Images
new_theorems: Set.Countable.image
---

# Intro

The image of a countable set under any function is countable: if `s` is listed as
`a₀, a₁, a₂, …`, then `f '' s` is listed (perhaps with repeats) as `f a₀, f a₁, f a₂, …`.

    Set.Countable.image (hs : s.Countable) (f : α → β) : (f '' s).Countable
-/

/-- If $s$ and $t$ are countable, so is $f[s] \cup t$. -/
theorem countable_image {α β : Type} (f : α → β) (s : Set α) (t : Set β) (hs : s.Countable)
    (ht : t.Countable) : (f '' s ∪ t).Countable := by
  hint "What shape is the goal? Which closure property produces that shape?"
  hint (hidden := true) "The goal is a union: reduce it to two goals with `Set.Countable.union`."
  hint (hidden := true) "Try `apply Set.Countable.union`."
  apply Set.Countable.union
  · hint "This is the image of a countable set."
    hint (hidden := true) "Try `exact Set.Countable.image hs f`."
    exact Set.Countable.image hs f
  · hint (hidden := true) "This is `ht`."
    exact ht

/-!
# Conclusion

Subsets, images and finite unions of countable sets are countable. Next, a set that is not.
-/
