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
id: counting.pigeonhole
title: The pigeonhole principle
new_theorems: Finset.exists_ne_map_eq_of_card_lt_of_maps_to Finset.coe_range Set.mem_Iio
disabled_tactics: decide
---

# Intro

If more than $n$ pigeons sit in $n$ holes, some hole holds at least two pigeons. Formally: if
$f$ maps a finite set $s$ into a finite set $t$ with $|t| < |s|$, then $f$ sends two different
elements of $s$ to the same place.

    Finset.exists_ne_map_eq_of_card_lt_of_maps_to :
      t.card < s.card → Set.MapsTo f ↑s ↑t → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = f y

Here `Set.MapsTo f ↑s ↑t` means `∀ x, x ∈ s → f x ∈ t` (the arrows `↑` view the finsets as
sets).

The claim: among any 6 natural numbers, two leave the same remainder on division by 5.

When you `apply` a lemma whose implicit argument Lean cannot guess from the goal, you can name it,
as in `apply foo (t := u)`.
-/

/-- Among any six natural numbers, two have the same remainder modulo 5. -/
theorem counting_pigeonhole (s : Finset ℕ) (h : s.card = 6) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x % 5 = y % 5 := by
  hint "This is a pigeonhole argument. What are the pigeons, and what are the holes?"
  hint (hidden := true) "The pigeons are the numbers in `s`, the holes are the remainders
  `0, …, 4`, i.e. `Finset.range 5`, and each number flies to `x % 5`. Apply the pigeonhole lemma,
  naming `t`."
  hint (hidden := true) "Try `apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.range 5)`."
  apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.range 5)
  · hint "First: there are fewer holes than pigeons."
    hint (hidden := true) "Rewrite the two sizes, then `norm_num`."
    hint (hidden := true) "Try `rw [Finset.card_range, {h}]` and then `norm_num`."
    rw [Finset.card_range, h]
    norm_num
  · hint "Second: every pigeon lands in a hole."
    hint (hidden := true) "Introduce `x` and the fact that it is in `s`: `intro x hx`."
    intro x hx
    hint "The goal says `x % 5` lies in `↑(Finset.range 5)`. Unfold that into an inequality."
    hint (hidden := true) "`Finset.coe_range` and `Set.mem_Iio` do the unfolding, with
    `simp only`."
    hint (hidden := true) "Try `simp only [Finset.coe_range, Set.mem_Iio]`."
    simp only [Finset.coe_range, Set.mem_Iio]
    hint "A remainder on division by 5 is less than 5."
    hint (hidden := true) "`omega` knows about `%`."
    omega

/-!
# Conclusion

The pigeonhole principle never tells you *which* two numbers collide, only that a collision
must happen. Proofs like this are non-constructive in spirit, yet perfectly rigorous.
-/
