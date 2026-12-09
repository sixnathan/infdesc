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
id: alternating-sums.in-integers
title: Subtracting in ℤ
---

# Intro

The textbook form of inclusion–exclusion uses subtraction:
$$|A \cup B| = |A| + |B| - |A \cap B|.$$
In `ℕ` subtraction is truncated, so the honest place to state this is `ℤ`. The sizes are natural
numbers, so Lean inserts casts `↑` to view them as integers.

Plan:

1. Get the `ℕ` equation `h` from `Finset.card_union_add_card_inter`.
2. Turn it into the same equation in `ℤ`. Write the statement you want and prove it with
   `exact_mod_cast h`, which moves casts around until `h` fits:

       have h' : ((A ∪ B).card : ℤ) + (A ∩ B).card = A.card + B.card := by exact_mod_cast h

3. Now `linarith` can finish.
-/

/-- $|A \cup B| = |A| + |B| - |A \cap B|$, as integers. -/
theorem alternating_sums_in_integers (A B : Finset ℕ) :
    ((A ∪ B).card : ℤ) = A.card + B.card - (A ∩ B).card := by
  hint "First the natural-number version: `have h := Finset.card_union_add_card_inter A B`."
  have h := Finset.card_union_add_card_inter A B
  hint "Now restate `{h}` in `ℤ`, proving it with `exact_mod_cast {h}`."
  hint (hidden := true) "Try
  `have h' : ((A ∪ B).card : ℤ) + (A ∩ B).card = A.card + B.card := by exact_mod_cast {h}`."
  have h' : ((A ∪ B).card : ℤ) + (A ∩ B).card = A.card + B.card := by exact_mod_cast h
  hint "The goal is a linear rearrangement of `{h'}`. Use `linarith`."
  linarith

/-!
# Conclusion

The pattern *prove it in `ℕ`, transfer it to `ℤ` with a cast tactic, then do algebra* comes up
whenever counting meets subtraction.
-/
