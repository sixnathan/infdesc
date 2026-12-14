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
id: counting.product
title: The product principle
new_theorems: Finset.card_product
disabled_tactics: simp norm_num decide
---

# Intro

**The product principle.** Choose an element of $A$, then independently one of $B$. The outcomes
are the pairs in $A \times B$, and there are $|A| \cdot |B|$ of them.

With `Finset.range n` the finset $\{0, 1, \ldots, n-1\}$:

```
Finset.card_product : (s ×ˢ t).card = s.card * t.card
Finset.card_range : (Finset.range n).card = n
```

Type `\x` then `\^s` for ×ˢ.
-/

/-- The grid $\{0,\ldots,n-1\}\times\{0,\ldots,m-1\}$ has $nm$ points. -/
theorem counting_product (n m : ℕ) : (Finset.range n ×ˢ Finset.range m).card = n * m := by
  hint "Which principle counts the elements of a product?"
  hint (hidden := true) "That is `Finset.card_product`. Rewrite with it."
  hint (hidden := true) "Try `rw [Finset.card_product]`."
  rw [Finset.card_product]
  hint "Both factors count a `Finset.range`."
  hint (hidden := true) "`Finset.card_range` counts them. One `rw` can use it twice."
  hint (hidden := true) "Try `rw [Finset.card_range, Finset.card_range]`."
  rw [Finset.card_range, Finset.card_range]

/-!
# Conclusion

On paper: $n$ choices of first coordinate, then $m$ of the second. The Lean proof is that
sentence, with each step replaced by its lemma.

# On paper
The grid $\{0, \ldots, n-1\} \times \{0, \ldots, m-1\}$ is the Cartesian product of two finite sets. By the product principle its size is the product of their sizes. The first set has $n$ elements and the second has $m$, so the grid has $n \cdot m$ points.
-/
