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
id: counting.sum
title: The sum principle
disabled_tactics: simp norm_num decide
goal_form: intro h hA hB
---

# Intro

**The sum principle.** If $A$ and $B$ are disjoint, then $|A \cup B| = |A| + |B|$.

`Disjoint A B` says the two finsets share no element. The lemma takes that proof as an argument:

```
Finset.card_union_of_disjoint : Disjoint A B → (A ∪ B).card = A.card + B.card
rw [Finset.card_union_of_disjoint hXY]
```
-/

/-- If $A$ and $B$ are disjoint with $|A| = 3$ and $|B| = 4$, then $|A \cup B| = 7$. -/
theorem counting_sum (A B : Finset ℕ) :
    Disjoint A B → A.card = 3 → B.card = 4 → (A ∪ B).card = 7 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h hA hB`."
  intro h hA hB
  hint "`A` and `B` don't overlap. What does that say about `A ∪ B`?"
  hint (hidden := true) "Use the sum principle with `{h}`."
  hint (hidden := true) "Try `rw [Finset.card_union_of_disjoint {h}]`."
  rw [Finset.card_union_of_disjoint h]
  hint "You know both sizes on the left."
  hint (hidden := true) "Try `rw [{hA}, {hB}]`."
  rw [hA, hB]

/-!
# Conclusion

`rw` closed `3 + 4 = 7` with `rfl`. Without disjointness the elements of $A \cap B$ count twice;
the next world corrects that with inclusion–exclusion.

# On paper
Since $A$ and $B$ are disjoint, the sum principle gives $|A \cup B| = |A| + |B| = 3 + 4 = 7$.
-/
