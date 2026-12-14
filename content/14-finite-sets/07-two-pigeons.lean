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
id: finite-sets.two-pigeons
title: Two in one hole
new_theorems: Fintype.exists_ne_map_eq_of_card_lt
---

# Intro

The pigeonhole principle is usually stated positively: two different pigeons share a hole.

```
Fintype.exists_ne_map_eq_of_card_lt (f : α → β) :
  Fintype.card β < Fintype.card α → ∃ x y, x ≠ y ∧ f x = f y
```

Ten people, three favourite colours: two of them share a favourite.
-/

/-- Any function $[10] \to [3]$ sends two different inputs to the same output. -/
theorem finite_sets_two_pigeons (f : Fin 10 → Fin 3) : ∃ i j, i ≠ j ∧ f i = f j := by
  hint "Compare the goal with the new theorem in your inventory."
  hint (hidden := true) "`apply` it, and only the size comparison remains."
  hint (hidden := true) "Try `apply Fintype.exists_ne_map_eq_of_card_lt`."
  apply Fintype.exists_ne_map_eq_of_card_lt
  hint "What are the two sizes?"
  hint (hidden := true) "Turn the sizes into numbers with `Fintype.card_fin`."
  hint (hidden := true) "Try `rw [Fintype.card_fin, Fintype.card_fin]` and then `norm_num`."
  rw [Fintype.card_fin, Fintype.card_fin]
  norm_num

/-!
# Conclusion

The proof never says which two inputs collide. Pigeonhole arguments prove existence without a
witness.

# On paper
The domain $[10]$ has $10$ elements and the codomain $[3]$ has $3$. Since $3 < 10$, the pigeonhole principle says $f$ is not injective: there are $i \ne j$ with $f(i) = f(j)$.
-/
