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
id: counting.binomial
title: Binomial coefficients count subsets
new_theorems: Finset.card_powersetCard
new_definitions: Finset.powersetCard
disabled_tactics: simp norm_num decide
---

# Intro

The book *defines* the binomial coefficient $\binom{n}{k}$ as the number of $k$-element subsets
of an $n$-element set. Lean defines `Nat.choose n k` (written `n.choose k`) by a recursion, and
then proves it counts subsets:

    Finset.card_powersetCard : (Finset.powersetCard k s).card = s.card.choose k

where `Finset.powersetCard k s` is the finset of all `k`-element subsets of `s`.

How many ways are there to choose a committee of 2 from 5 people?
-/

/-- A 5-element set has 10 two-element subsets. -/
theorem counting_binomial (s : Finset ℕ) (h : s.card = 5) : (Finset.powersetCard 2 s).card = 10 := by
  hint "First turn the count into a binomial coefficient, then use `{h}`."
  hint (hidden := true) "`Finset.card_powersetCard` turns the count into `s.card.choose 2`."
  hint (hidden := true) "Try `rw [Finset.card_powersetCard, {h}]`."
  rw [Finset.card_powersetCard, h]
  hint "The goal is `Nat.choose 5 2 = 10`, a concrete computation."
  hint (hidden := true) "Lean can compute it with `rfl`, just as before."
  rfl

/-!
# Conclusion

$\binom{5}{2} = 10$: there are 10 possible committees. In general $\binom{n}{k}$ counts the ways
to pick $k$ things out of $n$ when order does not matter.
-/
