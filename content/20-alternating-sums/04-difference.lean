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
id: alternating-sums.difference
title: What is only in A
new_theorems: Finset.card_sdiff_add_card_inter
---

# Intro

The elements of $A$ split into those outside $B$ and those inside $B$:
$$|A \setminus B| + |A \cap B| = |A|.$$
In Lean this is

    Finset.card_sdiff_add_card_inter s t : (s \ t).card + (s ∩ t).card = s.card

Here we count the students who take French but not German, with the numbers from the first
level of this world.
-/

/-- If $|A| = 10$ and $|A \cap B| = 3$ then $|A \setminus B| = 7$. -/
theorem alternating_sums_difference (A B : Finset ℕ) (hA : A.card = 10) (hAB : (A ∩ B).card = 3) :
    (A \ B).card = 7 := by
  hint "The elements of `A` split into those outside `B` and those inside `B`."
  hint (hidden := true) "Record that splitting as a hypothesis, with
  `Finset.card_sdiff_add_card_inter`."
  hint (hidden := true) "Try `have h := Finset.card_sdiff_add_card_inter A B`."
  have h := Finset.card_sdiff_add_card_inter A B
  hint "The rest is arithmetic."
  hint (hidden := true) "Try `omega`."
  omega

/-!
# Conclusion

Unlike `Finset.card_sdiff_of_subset` from the counting world, this lemma needs no hypothesis
$B \subseteq A$: it subtracts the overlap, not all of $B$.
-/
