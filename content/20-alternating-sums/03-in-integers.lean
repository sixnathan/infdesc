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

**Careful.** The textbook form subtracts:
$$|A \cup B| = |A| + |B| - |A \cap B|.$$
Subtraction in `ℕ` is truncated, so this belongs in `ℤ`. Lean inserts casts `↑` to view the
sizes as integers.
-/

/-- $|A \cup B| = |A| + |B| - |A \cap B|$, as integers. -/
theorem alternating_sums_in_integers (A B : Finset ℕ) :
    ((A ∪ B).card : ℤ) = A.card + B.card - (A ∩ B).card := by
  hint "Start from the subtraction-free version, which lives in `ℕ`."
  hint (hidden := true) "Try `have h := Finset.card_union_add_card_inter A B`."
  have h := Finset.card_union_add_card_inter A B
  hint "Now restate `{h}` as an equation in `ℤ`."
  hint (hidden := true) "State it with `have`; prove it with `exact_mod_cast {h}`."
  hint (hidden := true) "Try
  `have h' : ((A ∪ B).card : ℤ) + (A ∩ B).card = A.card + B.card := by exact_mod_cast {h}`."
  have h' : ((A ∪ B).card : ℤ) + (A ∩ B).card = A.card + B.card := by exact_mod_cast h
  hint "The goal is a linear rearrangement of `{h'}`."
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

Prove it in `ℕ`, move it to `ℤ` with a cast tactic, then do algebra. The pattern returns
whenever counting meets subtraction.

# On paper
By inclusion–exclusion, $|A \cup B| + |A \cap B| = |A| + |B|$. This is an equation between natural numbers, so it also holds when the same numbers are regarded as integers. In $\mathbb{Z}$ we may subtract $|A \cap B|$ from both sides, which gives $|A \cup B| = |A| + |B| - |A \cap B|$.
-/
