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
id: orders.distributive
title: Distributive lattices
new_theorems: inf_sup_left inf_sup_right sup_inf_left
new_definitions: DistribLattice
disabled_tactics: simp
---

# Intro

**Definition.** A *distributive lattice*, `[DistribLattice α]`, is one where $\sqcap$ and $\sqcup$
distribute over each other, as $\cap$ and $\cup$ do for sets. Not every lattice is one.

```
inf_sup_left : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c
inf_sup_right : (a ⊔ b) ⊓ c = a ⊓ c ⊔ b ⊓ c
sup_inf_left : a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c)
```

> `⊓` binds tighter than `⊔`, like `*` and `+`.
-/

/-- In a distributive lattice, $(a \sqcap b) \sqcup (a \sqcap c) \sqcup (a \sqcap d) = a \sqcap (b \sqcup c \sqcup d)$. -/
theorem orders_distributive {α : Type} [DistribLattice α] (a b c d : α) :
    (a ⊓ b) ⊔ (a ⊓ c) ⊔ (a ⊓ d) = a ⊓ (b ⊔ c ⊔ d) := by
  hint "Expand the right, or factor the left: which is easier?"
  hint (hidden := true) "`inf_sup_left` splits `a ⊓ (_ ⊔ d)`. Use it twice."
  hint (hidden := true) "Try `rw [inf_sup_left, inf_sup_left]`."
  rw [inf_sup_left, inf_sup_left]

/-!
# Conclusion

`rw` rewrote the first match, the outer `a ⊓ ((b ⊔ c) ⊔ d)`. The second rewrite then split
`a ⊓ (b ⊔ c)`.

# On paper
We expand the right-hand side using the distributive law $a ⊓ (y ⊔ z) = (a ⊓ y) ⊔ (a ⊓ z)$, first with $y = b ⊔ c$ and $z = d$, then with $y = b$ and $z = c$:
$$a ⊓ ((b ⊔ c) ⊔ d) = (a ⊓ (b ⊔ c)) ⊔ (a ⊓ d) = (a ⊓ b) ⊔ (a ⊓ c) ⊔ (a ⊓ d).$$
This is the left-hand side.
-/
