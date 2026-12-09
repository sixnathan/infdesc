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
title: "Boss: pairs of subsets"
new_theorems: Cardinal.power_add
disabled_tactics: simp norm_num ring
blocked_theorems: Cardinal.mul_eq_self
---

# Intro

Show that `𝒫(ℕ) × 𝒫(ℕ)` has the same cardinality as `𝒫(ℕ)`: a pair of subsets of `ℕ` carries no
more information than a single subset.

Informal proof, in cardinal arithmetic:

    |𝒫(ℕ) × 𝒫(ℕ)| = 2^ℵ₀ · 2^ℵ₀ = 2^(ℵ₀ + ℵ₀) = 2^ℵ₀ = |𝒫(ℕ)|.

The middle step is the law of exponents you proved, available as

    Cardinal.power_add a b c : a ^ (b + c) = a ^ b * a ^ c

and you will need it from right to left.
-/

open Cardinal

/-- $|\mathcal{P}(\mathbb{N}) \times \mathcal{P}(\mathbb{N})| = |\mathcal{P}(\mathbb{N})|$. -/
theorem cardinal_arithmetic_boss : #(Set ℕ × Set ℕ) = #(Set ℕ) := by
  hint "First turn the product into a multiplication of cardinals."
  hint (hidden := true) "`rw [← Cardinal.mul_def]`."
  rw [← Cardinal.mul_def]
  hint "Next express each power set as a power of `2`."
  hint (hidden := true) "`rw [Cardinal.mk_set]` (it rewrites all three occurrences)."
  rw [Cardinal.mk_set]
  hint "Combine the product of powers into one power."
  hint (hidden := true) "`rw [← Cardinal.power_add]`."
  rw [← Cardinal.power_add]
  hint (hidden := true) "Finish with `rw [Cardinal.mk_nat, Cardinal.aleph0_add_aleph0]`."
  rw [Cardinal.mk_nat, Cardinal.aleph0_add_aleph0]

/-!
# Conclusion

Infinite cardinals absorb: `2^ℵ₀ · 2^ℵ₀ = 2^ℵ₀`. In the same way `ℝ × ℝ` has the same
cardinality as `ℝ`, so the plane has no more points than the line.

That completes your tour of infinity: bijections define size, injections compare it,
Schröder–Bernstein makes the comparison antisymmetric, Cantor shows there is no largest size, and
cardinal arithmetic computes with these sizes.
-/
