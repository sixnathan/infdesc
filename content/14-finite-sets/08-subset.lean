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
id: finite-sets.subset
title: Subsets are smaller
new_theorems: Finset.card_le_card
goal_form: intro h ht
---

# Intro

A subset is no bigger than the set containing it, since inclusion is an injection.

```
Finset.card_le_card : s ⊆ t → s.card ≤ t.card
```
-/

/-- If $s \subseteq t$ and $|t| \le 5$, then $|s| \le 5$. -/
theorem finite_sets_subset (s t : Finset ℕ) :
    s ⊆ t → t.card ≤ 5 → s.card ≤ 5 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h ht`."
  intro h ht
  hint "How does `s.card` compare with `t.card`?"
  hint (hidden := true) "Record `Finset.card_le_card h` with `have`."
  hint (hidden := true) "Try `have h2 := Finset.card_le_card h`."
  have h2 := Finset.card_le_card h
  hint "Chain the two inequalities."
  hint (hidden := true) "`omega` chains inequalities between naturals. Try `omega`."
  omega

/-!
# Conclusion

`omega` treats `s.card` and `t.card` as unknown natural numbers and does the arithmetic.

# On paper
Since $s \subseteq t$, the inclusion map $s \to t$ is injective, so $|s| \le |t|$. Combined with $|t| \le 5$, this gives $|s| \le 5$.
-/
