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

Suppose you choose a first thing from a set $A$ and then, independently, a second thing from a
set $B$. The possible outcomes are the pairs $(a, b)$, that is, the elements of the Cartesian
product $A \times B$, and there are $|A| \cdot |B|$ of them. This is the **product principle**.

In Lean, the product of two finsets is written `A ×ˢ B` (type `\x` then `ˢ` with `\^s`), and the
product principle is the lemma `Finset.card_product`:

    (s ×ˢ t).card = s.card * t.card

We also need to count `Finset.range n`, the finset $\{0, 1, \ldots, n-1\}$. The lemma
`Finset.card_range` says `(Finset.range n).card = n`.

Count the points of the grid $\{0,\ldots,n-1\} \times \{0,\ldots,m-1\}$.
-/

/-- The grid $\{0,\ldots,n-1\}\times\{0,\ldots,m-1\}$ has $nm$ points. -/
theorem counting_product (n m : ℕ) : (Finset.range n ×ˢ Finset.range m).card = n * m := by
  hint "The goal counts the elements of a product of two finsets. Which principle counts those?"
  hint (hidden := true) "The product principle is `Finset.card_product`. Rewrite with it."
  hint (hidden := true) "Try `rw [Finset.card_product]`."
  rw [Finset.card_product]
  hint "Now both factors count a `Finset.range`."
  hint (hidden := true) "`Finset.card_range` counts them. You can rewrite with it twice in one
  `rw`."
  hint (hidden := true) "Try `rw [Finset.card_range, Finset.card_range]`."
  rw [Finset.card_range, Finset.card_range]

/-!
# Conclusion

On paper: a point of the grid is a choice of first coordinate ($n$ ways) followed by a choice of
second coordinate ($m$ ways), so there are $nm$ points. The Lean proof is the same argument, with
each sentence replaced by the lemma that justifies it.
-/
