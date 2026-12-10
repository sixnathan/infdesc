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
id: finite-sets.subset
title: Subsets are smaller
new_theorems: Finset.card_le_card
---

# Intro

A subset of a finite set is finite, and no bigger: if `s ⊆ t` then `|s| ≤ |t|`. (The inclusion
map `s → t` is an injection.) For `Finset`s, Mathlib calls this

    Finset.card_le_card : s ⊆ t → s.card ≤ t.card

Below, `t` has at most `5` elements and `s ⊆ t`.
-/

/-- If $s \subseteq t$ and $|t| \le 5$, then $|s| \le 5$. -/
theorem finite_sets_subset (s t : Finset ℕ) (h : s ⊆ t) (ht : t.card ≤ 5) : s.card ≤ 5 := by
  hint "How does `s.card` compare with `t.card`?"
  hint (hidden := true) "`Finset.card_le_card h : s.card ≤ t.card`. Record it with `have`."
  hint (hidden := true) "Try `have h2 := Finset.card_le_card h`."
  have h2 := Finset.card_le_card h
  hint "Chain the two inequalities."
  hint (hidden := true) "`h2 : s.card ≤ t.card` and `ht : t.card ≤ 5`. Try `omega` (or
    `linarith`)."
  omega

/-!
# Conclusion

`omega` treats `s.card` and `t.card` as unknown natural numbers and does the arithmetic for you.
-/
