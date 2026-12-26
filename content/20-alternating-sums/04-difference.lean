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
goal_form: intro hA hAB
---

# Intro

**Splitting a set.** The elements of $A$ lie either outside $B$ or inside it:
$$|A \setminus B| + |A \cap B| = |A|.$$

```
Finset.card_sdiff_add_card_inter s t : (s \ t).card + (s ∩ t).card = s.card
```
-/

/-- If $|A| = 10$ and $|A \cap B| = 3$ then $|A \setminus B| = 7$. -/
theorem alternating_sums_difference (A B : Finset ℕ) :
    A.card = 10 → (A ∩ B).card = 3 → (A \ B).card = 7 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hA hAB`."
  intro hA hAB
  hint "Split `A` along `B` and count both pieces."
  hint (hidden := true) "Record the split with `Finset.card_sdiff_add_card_inter`."
  hint (hidden := true) "Try `have h := Finset.card_sdiff_add_card_inter A B`."
  have h := Finset.card_sdiff_add_card_inter A B
  hint "The rest is arithmetic."
  hint (hidden := true) "Try `omega`."
  omega

/-!
# Conclusion

Unlike `Finset.card_sdiff_of_subset`, this needs no $B \subseteq A$: it subtracts only the
overlap, not all of $B$.

# On paper
Each element of $A$ is either not in $B$ or in $B$, so $A$ is the disjoint union of $A \setminus B$ and $A \cap B$. By the sum principle $|A \setminus B| + |A \cap B| = |A|$, so $|A \setminus B| = 10 - 3 = 7$.
-/
