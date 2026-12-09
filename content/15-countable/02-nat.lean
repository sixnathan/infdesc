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
id: countable.nat
title: ℕ is countable
blocked_theorems: instCountableNat Encodable.countable Countable.of_linearOrder_locallyFiniteOrder countable_of_linear_succ_pred_arch countable_of_Lindelof_of_discrete inferInstance not_uncountable_iff Cardinal.mk_le_aleph0_iff
---

# Intro

The simplest countable infinite set is `ℕ` itself: label each `n` by `n`. The labelling function
is the identity `id : ℕ → ℕ`, `id n = n`, and the identity is certainly injective.
-/

/-- $\mathbb{N}$ is countable. -/
theorem countable_nat : Countable ℕ := by
  hint "Unfold with `rw [countable_iff_exists_injective]`."
  rw [countable_iff_exists_injective]
  hint "Use the identity function: `use id`."
  use id
  hint "To prove injectivity, take `a` and `b` with `id a = id b`: `intro a b h`."
  intro a b h
  hint (hidden := true) "`id a` is just `a`, so `h` already says `a = b`: `exact h`."
  exact h

/-!
# Conclusion

A countable set is one that "looks no bigger than `ℕ`". So far so obvious; the interesting
question is which *other* sets are countable.
-/
