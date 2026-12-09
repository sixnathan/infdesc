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
id: finite-sets.push-cast
title: Pushing casts inwards
new_tactics: push_cast
new_theorems: Finset.card_insert_of_notMem
---

# Intro

Adding a new element `a ∉ s` to a finite set increases its size by one:

    Finset.card_insert_of_notMem : a ∉ s → (insert a s).card = s.card + 1

(`insert a s` is `{a} ∪ s`.) After rewriting with it you will be looking at `↑(s.card + 1)`, the
cast of a sum. The tactic `push_cast` pushes casts inwards through `+`, `*` and friends:
`↑(s.card + 1)` becomes `↑s.card + 1`. Then ordinary algebra in `ℤ` finishes.
-/

/-- If $a \notin s$ then $|\{a\} \cup s| - 1 = |s|$ (computed in $\mathbb{Z}$). -/
theorem finite_sets_push_cast (s : Finset ℕ) (a : ℕ) (ha : a ∉ s) :
    ((insert a s).card : ℤ) - 1 = s.card := by
  hint "First compute the size: `rw [Finset.card_insert_of_notMem ha]`."
  rw [Finset.card_insert_of_notMem ha]
  hint "Now push the cast inside the sum with `push_cast`."
  push_cast
  hint (hidden := true) "What is left is algebra in `ℤ`: `ring`."
  ring

/-!
# Conclusion

Three cast tactics:

- `norm_cast` moves a goal (or hypothesis) back to `ℕ`;
- `exact_mod_cast h` closes a goal with a fact that matches up to casts;
- `push_cast` pushes casts inwards so `ring`, `linarith` and friends can work in `ℤ`.
-/
