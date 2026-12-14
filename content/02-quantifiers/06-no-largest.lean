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
id: quantifiers.no-largest
title: No largest natural number
new_theorems: Nat.lt_add_one
disabled_tactics: tauto
blocked_theorems: NoMaxOrder.exists_gt
---

# Intro

There is no largest natural number. Lean's library supplies the fact you need, now in your
inventory.

```
Nat.lt_add_one k : k < k + 1
```

> Here the natural numbers are written `Nat`. Later worlds write `ℕ`.
-/

/-- For every natural number $n$ there is a natural number $m$ with $n < m$. -/
theorem quantifiers_no_largest : ∀ n : Nat, ∃ m : Nat, n < m := by
  hint "How do you prove a statement about every `n`?"
  hint (hidden := true) "Let `n` be arbitrary."
  hint (hidden := true) "Try `intro n`."
  intro n
  hint "What does a goal `∃ m, …` ask you for?"
  hint (hidden := true) "Which number is bigger than `n`?"
  hint (hidden := true) "Try `use n + 1`."
  use n + 1
  hint "Is there a theorem in your inventory that says exactly this?"
  hint (hidden := true) "Use the library fact `Nat.lt_add_one`."
  hint (hidden := true) "Try `exact Nat.lt_add_one n`."
  exact Nat.lt_add_one n

/-!
# Conclusion

The order of quantifiers matters: `m` may depend on `n`. Swapped, `∃ m, ∀ n, n < m` says some
number exceeds every number, which is false.

# On paper

Let $n \in \mathbb{N}$ be arbitrary, and take $m = n + 1$. Then $m \in \mathbb{N}$ and $n < n + 1 = m$. So for this $n$ a larger natural number exists, and since $n$ was arbitrary, every natural number has a larger one. Note that the witness $m$ was chosen after $n$ and depends on it.
-/
