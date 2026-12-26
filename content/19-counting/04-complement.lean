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
id: counting.complement
title: Counting what is left
new_theorems: Finset.card_sdiff_of_subset
disabled_tactics: simp norm_num decide
goal_form: intro hAB hB hA
---

# Intro

**Counting the complement.** Sometimes it is easier to count what you *don't* want. If
$A \subseteq B$, then $|B \setminus A| = |B| - |A|$.

```
Finset.card_sdiff_of_subset : A ⊆ B → (B \ A).card = B.card - A.card
```

Type `\\` for the `\` in `B \ A`.
-/

/-- If $A \subseteq B$, $|B| = 10$ and $|A| = 3$, then $|B \setminus A| = 7$. -/
theorem counting_complement (A B : Finset ℕ) :
    A ⊆ B → B.card = 10 → A.card = 3 → (B \ A).card = 7 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hAB hB hA`."
  intro hAB hB hA
  hint "With `{hAB} : A ⊆ B`, the size of `B \\ A` follows from sizes you know."
  hint (hidden := true) "Rewrite with `Finset.card_sdiff_of_subset {hAB}`, then `{hB}` and `{hA}`."
  hint (hidden := true) "Try `rw [Finset.card_sdiff_of_subset {hAB}, {hB}, {hA}]`."
  rw [Finset.card_sdiff_of_subset hAB, hB, hA]

/-!
# Conclusion

Subtraction in `ℕ` is truncated (`3 - 5 = 0`), so without `A ⊆ B` the formula would be false.

# On paper
Since $A \subseteq B$, every element of $B$ lies in exactly one of $A$ and $B \setminus A$, so $B$ is their disjoint union. By the sum principle $|B| = |A| + |B \setminus A|$, hence $|B \setminus A| = |B| - |A| = 10 - 3 = 7$.
-/
