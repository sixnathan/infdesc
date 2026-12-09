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

The claim: among any 6 natural numbers, two leave the same remainder on division by 5. The
pigeons are the numbers, the holes are the remainders $0, \ldots, 4$, i.e. `Finset.range 5`, and
$f(x) = x \bmod 5$.

When you `apply` the lemma, tell Lean which `t` you mean by writing `(t := Finset.range 5)`.
-/

/-- Among any six natural numbers, two have the same remainder modulo 5. -/
theorem counting_pigeonhole (s : Finset ℕ) (h : s.card = 6) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x % 5 = y % 5 := by
  hint "Apply the pigeonhole principle with the remainders as holes."
  hint (hidden := true) "Try `apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.range 5)`."
  apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.range 5)
  · hint "First: there are fewer holes than pigeons. Rewrite the two sizes, then `norm_num`."
    hint (hidden := true) "Try `rw [Finset.card_range, {h}]` and then `norm_num`."
    rw [Finset.card_range, h]
    norm_num
  · hint "Second: every pigeon lands in a hole. Introduce `x` and the fact that it is in `s`."
    intro x hx
    hint "The goal says `x % 5` lies in `↑(Finset.range 5)`. Unfold that with
    `simp only [Finset.coe_range, Set.mem_Iio]`; then it says `x % 5 < 5`."
    simp only [Finset.coe_range, Set.mem_Iio]
    omega

/-!
# Conclusion

The pigeonhole principle never tells you *which* two numbers collide, only that a collision
must happen. Proofs like this are non-constructive in spirit, yet perfectly rigorous.
-/
