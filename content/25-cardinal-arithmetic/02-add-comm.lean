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
id: cardinal-arithmetic.add-comm
title: Addition is commutative
disabled_tactics: simp norm_num ring
new_theorems: Equiv.sumComm
disabled_theorems: add_comm
blocked_theorems: AddCommMagma.add_comm add_comm' AddCommSemigroup.add_comm AddCommMonoid.add_comm AddCommMonoidWithOne.add_comm
---

# Intro

`α ⊕ β` and `β ⊕ α` are in bijection: swap the tags “left” and “right”.

```
Equiv.sumComm α β : α ⊕ β ≃ β ⊕ α
```

> The general `add_comm` is locked here.
-/

open Cardinal

/-- For all cardinals, $|\alpha| + |\beta| = |\beta| + |\alpha|$. -/
theorem cardinal_arithmetic_add_comm {α β : Type} : #α + #β = #β + #α := by
  hint "Turn both sides into cardinalities of types."
  hint (hidden := true) "Unfold both sums with `Cardinal.add_def`."
  hint (hidden := true) "Try `rw [Cardinal.add_def, Cardinal.add_def]`."
  rw [Cardinal.add_def, Cardinal.add_def]
  hint "Two types in bijection have the same cardinality."
  hint (hidden := true) "Try `exact Cardinal.mk_congr (Equiv.sumComm α β)`."
  exact Cardinal.mk_congr (Equiv.sumComm α β)

/-!
# Conclusion

Every law of cardinal arithmetic has this shape: a natural bijection between two constructions.

# On paper
Let $\alpha$ and $\beta$ be sets. By definition $|\alpha| + |\beta| = |\alpha ⊔ \beta|$ and $|\beta| + |\alpha| = |\beta ⊔ \alpha|$, so it suffices to find a bijection $\alpha ⊔ \beta \to \beta ⊔ \alpha$. Send the left copy of each $a \in \alpha$ to the right copy of $a$, and the right copy of each $b \in \beta$ to the left copy of $b$. Swapping the tags back is an inverse, so this map is a bijection, and the two cardinals are equal.
-/
