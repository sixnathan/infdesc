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
id: alternating-sums.union
title: Inclusion–exclusion for two sets
new_theorems: Finset.card_union_add_card_inter
---

# Intro

Adding $|A|$ and $|B|$ counts every element of $A \cup B$ once, except that elements of
$A \cap B$ are counted twice. So
$$|A \cup B| + |A \cap B| = |A| + |B|.$$

This form, with no subtraction, is the one Lean states:

    Finset.card_union_add_card_inter s t : (s ∪ t).card + (s ∩ t).card = s.card + t.card

Here `s` and `t` are explicit, so `Finset.card_union_add_card_inter A B` is a proof about `A` and
`B`.

A class has 10 students taking French and 7 taking German; 3 take both. How many take at least
one of the two languages?
-/

/-- If $|A| = 10$, $|B| = 7$ and $|A \cap B| = 3$ then $|A \cup B| = 14$. -/
theorem alternating_sums_union (A B : Finset ℕ) (hA : A.card = 10) (hB : B.card = 7)
    (hAB : (A ∩ B).card = 3) : (A ∪ B).card = 14 := by
  hint "Inclusion–exclusion relates four sizes, and you know three of them."
  hint (hidden := true) "Record inclusion–exclusion for `A` and `B` as a hypothesis, using
  `Finset.card_union_add_card_inter`."
  hint (hidden := true) "Try `have h := Finset.card_union_add_card_inter A B`."
  have h := Finset.card_union_add_card_inter A B
  hint "The rest is arithmetic."
  hint (hidden := true) "Try `omega`."
  omega

/-!
# Conclusion

$10 + 7 - 3 = 14$. The overlap was counted twice, so we subtracted it once.
-/
