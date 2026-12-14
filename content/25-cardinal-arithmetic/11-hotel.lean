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
id: cardinal-arithmetic.hotel
title: Hilbert's hotel, arithmetically
new_theorems: Cardinal.nat_add_aleph0
disabled_tactics: simp norm_num ring
blocked_theorems: Cardinal.mk_eq_aleph0 Cardinal.mk_denumerable
---

# Intro

`n` new guests arrive at the full hotel. Everyone moves up `n` rooms. As cardinals:

```
Cardinal.nat_add_aleph0 n : ↑n + ℵ₀ = ℵ₀
```
-/

open Cardinal

/-- $|[n] \sqcup \mathbb{N}| = \aleph_0$. -/
theorem cardinal_arithmetic_hotel (n : ℕ) : #(Fin n ⊕ ℕ) = ℵ₀ := by
  hint "Rewrite as a sum, compute both parts, then use `Cardinal.nat_add_aleph0`."
  hint (hidden := true) "Try `rw [← Cardinal.add_def, Cardinal.mk_fin, Cardinal.mk_nat, Cardinal.nat_add_aleph0]`."
  rw [← Cardinal.add_def, Cardinal.mk_fin, Cardinal.mk_nat, Cardinal.nat_add_aleph0]

/-!
# On paper
Let $n \in \mathbb{N}$. By definition $|[n] ⊔ \mathbb{N}| = n + \aleph_0$, so we need a bijection $[n] ⊔ \mathbb{N} \to \mathbb{N}$. Send $i \in [n]$ to $i - 1$ and $k \in \mathbb{N}$ to $n + k$. The first part maps bijectively onto $\{0, 1, \ldots, n - 1\}$ and the second onto $\{n, n + 1, \ldots\}$, and these two sets partition $\mathbb{N}$. So the map is a bijection, and $|[n] ⊔ \mathbb{N}| = \aleph_0$.
-/
