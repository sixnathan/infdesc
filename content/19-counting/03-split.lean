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
id: counting.split
title: Splitting by a property
new_theorems: Finset.card_filter_add_card_filter_not
disabled_tactics: simp norm_num decide
---

# Intro

A common use of the sum principle: sort the elements of $s$ into those with some property $p$
and those without it. Every element lands in exactly one pile, so the two counts add up to $|s|$.

In Lean, `{x ∈ s | p x}` is the finset of elements of `s` satisfying `p`. The lemma

    Finset.card_filter_add_card_filter_not (p) :
      {x ∈ s | p x}.card + {x ∈ s | ¬ p x}.card = s.card

says exactly this. Its `s` is implicit, so Lean works it out from the goal. If you want to state
the fact as a `have`, name `s` explicitly:

    have h := Finset.card_filter_add_card_filter_not (s := s) (fun x => x % 2 = 0)

Then `omega` can do the arithmetic.
-/

/-- If a set of 10 natural numbers contains exactly 4 even numbers, it contains exactly 6 odd
ones. -/
theorem counting_split (s : Finset ℕ) (hs : s.card = 10) (he : {x ∈ s | x % 2 = 0}.card = 4) :
    {x ∈ s | ¬ x % 2 = 0}.card = 6 := by
  hint "Sort `s` into even and odd elements. Record the sum principle for this split as a
  hypothesis, then let `omega` finish."
  hint (hidden := true) "Try
  `have h := Finset.card_filter_add_card_filter_not (s := s) (fun x => x % 2 = 0)`."
  have h := Finset.card_filter_add_card_filter_not (s := s) (fun x => x % 2 = 0)
  hint "Now `{h}`, `{hs}` and `{he}` together pin down the number you want. `omega` will see it."
  omega

/-!
# Conclusion

This is how counting proofs usually go: one lemma gives an equation between sizes, and
arithmetic does the rest.
-/
