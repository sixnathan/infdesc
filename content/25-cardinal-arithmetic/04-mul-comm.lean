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
id: cardinal-arithmetic.mul-comm
title: Multiplication is commutative
disabled_tactics: simp norm_num ring
new_theorems: Equiv.prodComm
blocked_theorems: mul_comm mul_comm' CommSemigroup.mul_comm CommMagma.mul_comm CommMonoid.mul_comm CommSemiring.mul_comm NonAssocCommSemiring.mul_comm NonUnitalNonAssocCommSemiring.mul_comm NonUnitalCommSemiring.mul_comm
---

# Intro

`(a, b) ↦ (b, a)` is a bijection:

```
Equiv.prodComm α β : α × β ≃ β × α
```
-/

open Cardinal

/-- For all cardinals, $|\alpha| \cdot |\beta| = |\beta| \cdot |\alpha|$. -/
theorem cardinal_arithmetic_mul_comm {α β : Type} : #α * #β = #β * #α := by
  hint "Compare the proof that addition is commutative."
  hint (hidden := true) "Unfold with `Cardinal.mul_def` twice, then use `Equiv.prodComm`."
  hint (hidden := true) "Try `rw [Cardinal.mul_def, Cardinal.mul_def]`, then `exact Cardinal.mk_congr (Equiv.prodComm α β)`."
  rw [Cardinal.mul_def, Cardinal.mul_def]
  exact Cardinal.mk_congr (Equiv.prodComm α β)

/-!
# On paper
Let $\alpha$ and $\beta$ be sets. By definition $|\alpha| \cdot |\beta| = |\alpha \times \beta|$ and $|\beta| \cdot |\alpha| = |\beta \times \alpha|$. The map $\alpha \times \beta \to \beta \times \alpha$ given by $(a, b) \mapsto (b, a)$ has as inverse the map $(b, a) \mapsto (a, b)$, so it is a bijection. Hence the two sets have the same cardinality, and $|\alpha| \cdot |\beta| = |\beta| \cdot |\alpha|$.
-/
