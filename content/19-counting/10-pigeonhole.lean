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
goal_form: intro h
---

# Intro

**The pigeonhole principle.** If $f$ maps a finite set $s$ into $t$ and $|t| < |s|$, then two
different elements of $s$ have the same image.

```
Finset.exists_ne_map_eq_of_card_lt_of_maps_to :
  t.card < s.card → Set.MapsTo f ↑s ↑t → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = f y
```

`Set.MapsTo f ↑s ↑t` means `∀ x, x ∈ s → f x ∈ t`. When `apply` cannot guess an implicit
argument, name it, as in `apply foo (t := u)`.
-/

/-- Among any six natural numbers, two have the same remainder modulo 5. -/
theorem counting_pigeonhole (s : Finset ℕ) :
    s.card = 6 → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x % 5 = y % 5 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "A pigeonhole argument. What are the pigeons, and what are the holes?"
  hint (hidden := true) "Each `x` flies to hole `x % 5` in `Finset.range 5`. Name `t`."
  hint (hidden := true) "Try `apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.range 5)`."
  apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.range 5)
  · hint "First: there are fewer holes than pigeons."
    hint (hidden := true) "Rewrite the two sizes, then `norm_num`."
    hint (hidden := true) "Try `rw [Finset.card_range, {h}]`, then `norm_num`."
    rw [Finset.card_range, h]
    norm_num
  · hint "Second: every pigeon lands in a hole."
    hint (hidden := true) "Try `intro x hx`."
    intro x hx
    hint "Unfold `x % 5 ∈ ↑(Finset.range 5)` into an inequality."
    hint (hidden := true) "`Finset.coe_range` and `Set.mem_Iio` unfold it, with `simp only`."
    hint (hidden := true) "Try `simp only [Finset.coe_range, Set.mem_Iio]`."
    simp only [Finset.coe_range, Set.mem_Iio]
    hint "A remainder on division by 5 is less than 5."
    hint (hidden := true) "`omega` knows about `%`. Try `omega`."
    omega

/-!
# Conclusion

The principle never says *which* two numbers collide, only that some two must.

# On paper
Send each $x \in s$ to its remainder on division by $5$. Remainders on division by $5$ are less than $5$, so this is a function from $s$ to $\{0, 1, 2, 3, 4\}$. The target has $5$ elements and $|s| = 6 > 5$, so by the pigeonhole principle there are distinct $x, y \in s$ with the same image, that is, $x \equiv y$ (mod $5$).
-/
