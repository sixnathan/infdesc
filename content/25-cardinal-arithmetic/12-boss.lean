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
id: cardinal-arithmetic.boss
title: "Pairs of subsets"
new_theorems: Cardinal.power_add
disabled_tactics: simp norm_num ring
blocked_theorems: Cardinal.mul_eq_self
---

# Intro

A pair of subsets of `ℕ` carries no more information than a single subset. The law of exponents
you proved is now available:

```
Cardinal.power_add a b c : a ^ (b + c) = a ^ b * a ^ c
```
-/

open Cardinal

/-- $|\mathcal{P}(\mathbb{N}) \times \mathcal{P}(\mathbb{N})| = |\mathcal{P}(\mathbb{N})|$. -/
theorem cardinal_arithmetic_pairs_subsets : #(Set ℕ × Set ℕ) = #(Set ℕ) := by
  hint "Write each side as a power of `2`, then use exponent laws."
  hint (hidden := true) "Plan: `2^ℵ₀ · 2^ℵ₀ = 2^(ℵ₀ + ℵ₀) = 2^ℵ₀`. Start with the product."
  hint (hidden := true) "Try `rw [← Cardinal.mul_def]`."
  rw [← Cardinal.mul_def]
  hint "Express each power set as a power of `2`."
  hint (hidden := true) "Try `rw [Cardinal.mk_set]`."
  rw [Cardinal.mk_set]
  hint "Combine the product of powers into one power."
  hint (hidden := true) "Try `rw [← Cardinal.power_add]`."
  rw [← Cardinal.power_add]
  hint "What is `ℵ₀ + ℵ₀`?"
  hint (hidden := true) "Try `rw [Cardinal.mk_nat, Cardinal.aleph0_add_aleph0]`."
  rw [Cardinal.mk_nat, Cardinal.aleph0_add_aleph0]

/-!
# Conclusion

Infinite cardinals absorb: `2^ℵ₀ · 2^ℵ₀ = 2^ℵ₀`. In the same way `ℝ × ℝ` has the cardinality of
`ℝ`: the plane has no more points than the line.

# On paper
Since $|\mathcal{P}(\mathbb{N})| = 2^{\aleph_0}$, the laws of cardinal arithmetic give
$$|\mathcal{P}(\mathbb{N}) \times \mathcal{P}(\mathbb{N})| = 2^{\aleph_0} \cdot 2^{\aleph_0} = 2^{\aleph_0 + \aleph_0} = 2^{\aleph_0} = |\mathcal{P}(\mathbb{N})|,$$
using the law of exponents and then $\aleph_0 + \aleph_0 = \aleph_0$. The bijection behind this computation sends $(S, T)$ to $\{2s : s \in S\} \cup \{2t + 1 : t \in T\}$; its inverse sends $U$ to $(\{k : 2k \in U\}, \{k : 2k + 1 \in U\})$.
-/
