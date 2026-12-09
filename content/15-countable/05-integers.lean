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
id: countable.integers
title: The integers
new_theorems: Function.Surjective.countable
blocked_theorems: instCountableInt Encodable.countable Countable.of_linearOrder_locallyFiniteOrder countable_of_Lindelof_of_discrete inferInstance not_uncountable_iff Cardinal.mk_le_aleph0_iff
---

# Intro

Countability passes along surjections as well: if `α` is countable and `f : α → β` is
surjective, then `β` is countable. (List the elements of `α` and apply `f`; every element of `β`
shows up somewhere in the new list.)

    Function.Surjective.countable [Countable α] (hf : Function.Surjective f) : Countable β

Every integer is a difference of two naturals, so `(a, b) ↦ a - b` is a surjection
`ℕ × ℕ → ℤ`. Since `ℕ × ℕ` is countable, so is `ℤ`.

To hit `z : ℤ`, use the pair `(z.toNat, (-z).toNat)`, where `z.toNat` is `z` if `z ≥ 0` and `0`
otherwise. `omega` understands `toNat`.
-/

/-- $\mathbb{Z}$ is countable. -/
theorem countable_integers : Countable ℤ := by
  hint "Name the surjection:
    `apply Function.Surjective.countable (f := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)`."
  apply Function.Surjective.countable (f := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
  hint "To prove surjectivity, take an arbitrary integer: `intro z`."
  intro z
  hint "Which pair maps to `z`? Try `use (z.toNat, (-z).toNat)`."
  use (z.toNat, (-z).toNat)
  hint (hidden := true) "Tidy up the goal with `dsimp`, then `omega` finishes."
  dsimp
  omega

/-!
# Conclusion

The book lists the integers as `0, 1, -1, 2, -2, …`. Composing surjections gives the same result
with less bookkeeping.
-/
