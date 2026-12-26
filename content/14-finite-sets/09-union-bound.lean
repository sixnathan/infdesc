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
id: finite-sets.union-bound
title: Sizes of unions
new_theorems: Finset.card_union_le
goal_form: intro hs ht
---

# Intro

A union is at most as big as the two sizes added. Elements in both sets count twice on the right.

```
Finset.card_union_le (s t : Finset α) : (s ∪ t).card ≤ s.card + t.card
```
-/

/-- If $|s| = 3$ and $|t| = 4$, then $|s \cup t| \le 7$. -/
theorem finite_sets_union_bound (s t : Finset ℕ) :
    s.card = 3 → t.card = 4 → (s ∪ t).card ≤ 7 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hs ht`."
  intro hs ht
  hint "Which theorem bounds the size of a union?"
  hint (hidden := true) "Try `have h := Finset.card_union_le s t`."
  have h := Finset.card_union_le s t
  hint "Substitute the sizes you know."
  hint (hidden := true) "Try `rw [hs, ht] at h`, then `exact h`."
  rw [hs, ht] at h
  exact h

/-!
# Conclusion

Equality can fail: `{1, 2} ∪ {2, 3}` has `3` elements, not `4`.

# On paper
For any finite sets, $|s \cup t| \le |s| + |t|$: listing the elements of $s$ followed by those of $t$ covers $s \cup t$, possibly with repeats. Substituting $|s| = 3$ and $|t| = 4$ gives $|s \cup t| \le 7$.
-/
