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
id: counting.powerset
title: Counting subsets
new_theorems: Finset.card_powerset
new_definitions: Finset.powerset
disabled_tactics: simp norm_num decide
goal_form: intro h
---

# Intro

**Counting subsets.** Build a subset of an $n$-element set by deciding *in* or *out* for each
element. By the product principle there are $2^n$ subsets.

`s.powerset` is the finset of all subsets of `s`:

```
Finset.card_powerset : s.powerset.card = 2 ^ s.card
```
-/

/-- A 3-element set has 8 subsets. -/
theorem counting_powerset (s : Finset ℕ) :
    s.card = 3 → s.powerset.card = 8 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Express the number of subsets in terms of `s.card`."
  hint (hidden := true) "Rewrite with `Finset.card_powerset`, then with `{h}`."
  hint (hidden := true) "Try `rw [Finset.card_powerset, {h}]`."
  rw [Finset.card_powerset, h]
  hint "Both sides of `2 ^ 3 = 8` are concrete numbers."
  hint (hidden := true) "Lean can compute both sides. Try `rfl`."
  rfl

/-!
# Conclusion

`rfl` closes an equation whose two sides compute to the same value, as small concrete numbers
like `2 ^ 3` do.

# On paper
A subset of $s$ is determined by deciding, independently for each element of $s$, whether it is in or out. By the product principle a set with $n$ elements has $2^n$ subsets. Since $|s| = 3$, $s$ has $2^3 = 8$ subsets.
-/
