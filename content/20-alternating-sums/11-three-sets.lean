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

**Inclusion–exclusion for three sets.** The alternating pattern comes into view:
$$|A \cup B \cup C| = |A| + |B| + |C| - |A \cap B| - |A \cap C| - |B \cap C| + |A \cap B \cap C|.$$
-/

/-- Inclusion–exclusion for three finite sets. -/
theorem alternating_sums_three_sets (A B C : Finset ℕ) :
    ((A ∪ B ∪ C).card : ℤ) = A.card + B.card + C.card - (A ∩ B).card - (A ∩ C).card
      - (B ∩ C).card + (A ∩ B ∩ C).card := by
  hint "Derive it from the two-set formula, used three times."
  hint (hidden := true) "Use it on `A ∪ B` and `C`, `A` and `B`, `A ∩ C` and `B ∩ C`."
  hint (hidden := true) "Try `have h1 := Finset.card_union_add_card_inter (A ∪ B) C`,
  `have h2 := Finset.card_union_add_card_inter A B` and
  `have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)`."
  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  hint "`{h1}` mentions `(A ∪ B) ∩ C`. You proved an identity about it."
  hint (hidden := true) "Prove `(A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C)` as `e1`."
  hint (hidden := true) "Try `have e1 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by`, then
  `ext x`, `simp only [Finset.mem_union, Finset.mem_inter]`, `tauto`."
  have e1 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  hint "`{h3}` mentions `(A ∩ C) ∩ (B ∩ C)`, also not in the goal."
  hint (hidden := true) "Prove it equals `A ∩ B ∩ C` as `e2`, like `e1`."
  hint (hidden := true) "Try `have e2 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by`, then
  `ext x`, `simp only [Finset.mem_inter]`, `tauto`."
  have e2 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  hint "Put the two identities to work in the hypotheses."
  hint (hidden := true) "Try `rw [{e1}] at {h1}` and `rw [{e2}] at {h3}`."
  rw [e1] at h1
  rw [e2] at h3
  hint "All the sizes now match those in the goal."
  hint (hidden := true) "`omega` handles the casts too. Try `omega`."
  omega

/-!
# Conclusion

For $n$ sets the pattern continues, ending with sign $(-1)^{n+1}$ on the intersection of all
$n$. The involution principle gives one proof.

# On paper
Apply two-set inclusion–exclusion to $A \cup B$ and $C$: $|A \cup B \cup C| = |A \cup B| + |C| - |(A \cup B) \cap C|$. Again by the two-set formula, $|A \cup B| = |A| + |B| - |A \cap B|$. By distributivity $(A \cup B) \cap C = (A \cap C) \cup (B \cap C)$, and $(A \cap C) \cap (B \cap C) = A \cap B \cap C$, so a third use of the formula gives $|(A \cup B) \cap C| = |A \cap C| + |B \cap C| - |A \cap B \cap C|$. Substituting both into the first equation gives the result.
-/
