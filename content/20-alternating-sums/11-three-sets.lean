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
id: alternating-sums.three-sets
title: "Boss: inclusion–exclusion for three sets"
---

# Intro

For three sets the alternating pattern becomes visible:
$$|A \cup B \cup C| = |A| + |B| + |C| - |A \cap B| - |A \cap C| - |B \cap C| + |A \cap B \cap C|.$$
-/

/-- Inclusion–exclusion for three finite sets. -/
theorem alternating_sums_three_sets (A B C : Finset ℕ) :
    ((A ∪ B ∪ C).card : ℤ) = A.card + B.card + C.card - (A ∩ B).card - (A ∩ C).card
      - (B ∩ C).card + (A ∩ B ∩ C).card := by
  hint "Derive it from the two-set formula, applied three times."
  hint (hidden := true) "Apply it to `A ∪ B` and `C`, to `A` and `B`, and to `A ∩ C` and `B ∩ C`."
  hint (hidden := true) "Try `have h1 := Finset.card_union_add_card_inter (A ∪ B) C`,
  `have h2 := Finset.card_union_add_card_inter A B` and
  `have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)`."
  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  hint "`{h1}` mentions `(A ∪ B) ∩ C`, which is not one of the sets in the goal. You proved an
  identity about it a few levels ago."
  hint (hidden := true) "Prove the distributive law `(A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C)` as `e1`."
  hint (hidden := true) "Try `have e1 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by` followed by
  `ext x`, `simp only [Finset.mem_union, Finset.mem_inter]`, `tauto`."
  have e1 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  hint "`{h3}` mentions `(A ∩ C) ∩ (B ∩ C)`, also not one of the sets in the goal."
  hint (hidden := true) "Prove that it equals `A ∩ B ∩ C` as `e2`, the same way as `e1`."
  hint (hidden := true) "Try `have e2 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by` followed by
  `ext x`, `simp only [Finset.mem_inter]`, `tauto`."
  have e2 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  hint "Now put the two identities to work in the hypotheses."
  hint (hidden := true) "Try `rw [{e1}] at {h1}` and `rw [{e2}] at {h3}`."
  rw [e1] at h1
  rw [e2] at h3
  hint "All the sizes now match those in the goal."
  hint (hidden := true) "Finish with `omega`; it handles the casts to `ℤ` too."
  omega

/-!
# Conclusion

World complete! The general inclusion–exclusion principle for $n$ sets follows the same pattern:
add single sets, subtract pairs, add triples, and so on, ending with sign $(-1)^{n+1}$ on the
intersection of all $n$. One way to prove it is the involution principle you met in the previous
level.
-/
