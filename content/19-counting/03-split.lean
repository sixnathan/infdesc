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
id: counting.split
title: Splitting by a property
new_theorems: Finset.card_filter_add_card_filter_not
disabled_tactics: simp norm_num decide
goal_form: intro hs he
---

# Intro

**Splitting by a property.** Sort the elements of $s$ into those with property $p$ and those
without. Each lands in exactly one pile, so the two counts add up to $|s|$.

```
Finset.card_filter_add_card_filter_not (p) :
  {x ∈ s | p x}.card + {x ∈ s | ¬ p x}.card = s.card
```

Its `s` is implicit. To state the fact with `have`, name it:

```
have ht := Finset.card_filter_add_card_filter_not (s := t) (fun y => y < 5)
```
-/

/-- A 10-element set with exactly 4 even numbers has exactly 6 odd ones. -/
theorem counting_split (s : Finset ℕ) :
    s.card = 10 → {x ∈ s | x % 2 = 0}.card = 4 → {x ∈ s | ¬ x % 2 = 0}.card = 6 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hs he`."
  intro hs he
  hint "Every element of `s` is even or odd, never both."
  hint (hidden := true) "Record the even/odd split with `Finset.card_filter_add_card_filter_not`."
  hint (hidden := true) "Try
  `have h := Finset.card_filter_add_card_filter_not (s := s) (fun x => x % 2 = 0)`."
  have h := Finset.card_filter_add_card_filter_not (s := s) (fun x => x % 2 = 0)
  hint "`{h}`, `{hs}` and `{he}` pin down the number you want."
  hint (hidden := true) "Only arithmetic is left. Try `omega`."
  omega

/-!
# Conclusion

Counting proofs often go like this: one lemma gives an equation between sizes, and arithmetic
does the rest.

# On paper
Every element of $s$ is either even or not even, and not both, so $s$ is the disjoint union of $E = \{x \in s : x \text{ even}\}$ and $O = \{x \in s : x \text{ not even}\}$. By the sum principle $|E| + |O| = |s| = 10$. Since $|E| = 4$, it follows that $|O| = 10 - 4 = 6$.
-/
