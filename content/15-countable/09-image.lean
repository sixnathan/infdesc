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
goal_form: intro hs ht
---

# Intro

If `s` is listed as `a₀, a₁, a₂, …`, then `f '' s` is listed, perhaps with repeats, as
`f a₀, f a₁, f a₂, …`.

```
Set.Countable.image (hs : s.Countable) (f : α → β) : (f '' s).Countable
```
-/

/-- If $s$ and $t$ are countable, so is $f[s] \cup t$. -/
theorem countable_image {α β : Type} (f : α → β) (s : Set α) (t : Set β) :
    s.Countable → t.Countable → (f '' s ∪ t).Countable := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hs ht`."
  intro hs ht
  hint "What shape is the goal? Which closure property produces that shape?"
  hint (hidden := true) "It's a union. Split it with `Set.Countable.union`."
  hint (hidden := true) "Try `apply Set.Countable.union`."
  apply Set.Countable.union
  · hint "This is the image of a countable set."
    hint (hidden := true) "Try `exact Set.Countable.image hs f`."
    exact Set.Countable.image hs f
  · hint (hidden := true) "Try `exact ht`."
    exact ht

/-!
# Conclusion

Subsets, images and finite unions of countable sets stay countable.

# On paper
First, $f[s]$ is countable: if $s$ is empty so is $f[s]$, and otherwise a listing $a_0, a_1, a_2, \ldots$ of $s$ gives the listing $f(a_0), f(a_1), f(a_2), \ldots$ of $f[s]$, possibly with repeats. Since $t$ is countable and a union of two countable sets is countable, $f[s] \cup t$ is countable.
-/
