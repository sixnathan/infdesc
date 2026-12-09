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
id: countable.pairs
title: Pairs of naturals
new_definitions: Nat.pair
new_theorems: Nat.pair_eq_pair
blocked_theorems: instCountableProd countable_prod_swap Encodable.countable countable_of_Lindelof_of_discrete inferInstance not_uncountable_iff Cardinal.mk_le_aleph0_iff
---

# Intro

Is `ℕ × ℕ` countable? It is like an infinite grid. Cantor's idea: walk through the grid along
diagonals, `(0,0), (0,1), (1,0), (0,2), (1,1), (2,0), …`, and number the points as you go.

Mathlib has a pairing function `Nat.pair : ℕ → ℕ → ℕ` that turns a pair into a single number,
and it never sends two different pairs to the same number:

    Nat.pair_eq_pair : Nat.pair a b = Nat.pair c d ↔ a = c ∧ b = d

Use the injection `p ↦ Nat.pair p.1 p.2` to show `ℕ × ℕ` is countable. (`p.1` and `p.2` are the
two coordinates of the pair `p`.)
-/

/-- $\mathbb{N} \times \mathbb{N}$ is countable. -/
theorem countable_pairs : Countable (ℕ × ℕ) := by
  hint "Start as usual with `rw [countable_iff_exists_injective]`."
  rw [countable_iff_exists_injective]
  hint "Give the labelling: `use fun p => Nat.pair p.1 p.2`."
  use fun p => Nat.pair p.1 p.2
  hint "Take two pairs, split them into coordinates right away:
    `rintro ⟨a, b⟩ ⟨c, d⟩ h`."
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  hint "Now `h : Nat.pair a b = Nat.pair c d`. Rewrite it with `Nat.pair_eq_pair`."
  rw [Nat.pair_eq_pair] at h
  hint "Now `h : a = c ∧ b = d`. Substitute both equations: `obtain ⟨rfl, rfl⟩ := h`."
  obtain ⟨rfl, rfl⟩ := h
  hint (hidden := true) "Both sides are now `(a, b)`: `rfl`."
  rfl

/-!
# Conclusion

Writing `rfl` as a pattern in `obtain` substitutes the equation everywhere, a handy trick.

Mathlib knows that `ℕ × ℕ` is countable, so from now on Lean finds this fact by itself whenever an
argument needs it.
-/
