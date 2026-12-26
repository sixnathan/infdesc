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
id: counting.binomial
title: Binomial coefficients count subsets
new_theorems: Finset.card_powersetCard
new_definitions: Finset.powersetCard
disabled_tactics: simp norm_num decide
goal_form: intro h
---

# Intro

**Definition.** The book defines $\binom{n}{k}$ as the number of $k$-element subsets of an
$n$-element set. Lean defines `n.choose k` by recursion, then proves that it counts subsets:

```
Finset.card_powersetCard : (Finset.powersetCard k s).card = s.card.choose k
```

`Finset.powersetCard k s` is the finset of `k`-element subsets of `s`.
-/

/-- A 5-element set has 10 two-element subsets. -/
theorem counting_binomial (s : Finset ℕ) :
    s.card = 5 → (Finset.powersetCard 2 s).card = 10 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Turn the count into a binomial coefficient, then use `{h}`."
  hint (hidden := true) "`Finset.card_powersetCard` turns it into `s.card.choose 2`."
  hint (hidden := true) "Try `rw [Finset.card_powersetCard, {h}]`."
  rw [Finset.card_powersetCard, h]
  hint "`Nat.choose 5 2 = 10` is a concrete computation."
  hint (hidden := true) "Lean can compute it. Try `rfl`."
  rfl

/-!
# Conclusion

From 5 people there are $\binom{5}{2} = 10$ committees of 2: $\binom{n}{k}$ counts choices in
which order does not matter.

# On paper
By definition, an $n$-element set has $\binom{n}{k}$ subsets with $k$ elements. Since $|s| = 5$, the number of two-element subsets of $s$ is $\binom{5}{2} = \frac{5 \cdot 4}{2} = 10$.
-/
