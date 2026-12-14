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
id: cardinal-arithmetic.aleph0-add
title: Aleph-null plus aleph-null
new_definitions: Cardinal.aleph0
new_theorems: Cardinal.mk_nat Cardinal.aleph0_add_aleph0
disabled_tactics: simp norm_num ring
blocked_theorems: Cardinal.mk_eq_aleph0 Cardinal.mk_denumerable
---

# Intro

**Definition.** The cardinality of `ℕ` is *ℵ₀* (“aleph-null”).

```
Cardinal.mk_nat : #ℕ = ℵ₀
Cardinal.aleph0_add_aleph0 : ℵ₀ + ℵ₀ = ℵ₀
```

Two copies of `ℕ` fit into one: send the left copy to the evens and the right copy to the odds.

Type `\aleph0` for ℵ₀.
-/

open Cardinal

/-- $|\mathbb{N} \sqcup \mathbb{N}| = \aleph_0$. -/
theorem cardinal_arithmetic_aleph0_add : #(ℕ ⊕ ℕ) = ℵ₀ := by
  hint "Write the disjoint union as a sum, then use both facts."
  hint (hidden := true) "Try `rw [← Cardinal.add_def, Cardinal.mk_nat, Cardinal.aleph0_add_aleph0]`."
  rw [← Cardinal.add_def, Cardinal.mk_nat, Cardinal.aleph0_add_aleph0]

/-!
# Conclusion

Cancellation fails: `ℵ₀ + ℵ₀ = ℵ₀ + 0` does not imply `ℵ₀ = 0`.

# On paper
By definition $|\mathbb{N} ⊔ \mathbb{N}| = |\mathbb{N}| + |\mathbb{N}| = \aleph_0 + \aleph_0$, so we must show $\aleph_0 + \aleph_0 = \aleph_0$, that is, find a bijection $\mathbb{N} ⊔ \mathbb{N} \to \mathbb{N}$. Send the left copy of $k$ to $2k$ and the right copy of $k$ to $2k + 1$. Every natural number is either even or odd but not both, and is $2k$ or $2k + 1$ for exactly one $k$, so this map is a bijection.
-/
