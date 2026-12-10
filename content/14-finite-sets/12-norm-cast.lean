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
id: finite-sets.norm-cast
title: Sizes as integers
new_tactics: norm_cast
---

# Intro

Sizes are natural numbers, but we often want to compute with them in `ℤ`, where subtraction
behaves (in `ℕ`, `3 - 5 = 0`). Writing `(s.card : ℤ)` turns the natural number into an integer;
Lean shows this *cast* as `↑s.card`.

A statement about casts of natural numbers is usually equivalent to the same statement in `ℕ`.
The tactic `norm_cast` removes the casts from the goal for you (*normalises casts*), moving it
back to `ℕ`.
-/

/-- If $s \subseteq t$ then $|s| \le |t|$, read as integers. -/
theorem finite_sets_norm_cast (s t : Finset ℕ) (h : s ⊆ t) : (s.card : ℤ) ≤ t.card := by
  hint "The casts are in the way."
  hint (hidden := true) "Remove them with the new tactic."
  hint (hidden := true) "Try `norm_cast`."
  norm_cast
  hint "The goal is now in `ℕ`. Which theorem compares the sizes of a subset and a superset?"
  hint (hidden := true) "Try `exact Finset.card_le_card h`."
  exact Finset.card_le_card h

/-!
# Conclusion

`norm_cast` also works on a hypothesis: `norm_cast at h`.
-/
