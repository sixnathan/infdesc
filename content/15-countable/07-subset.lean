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
id: countable.subset
title: Countable subsets
new_definitions: Set.Countable
new_theorems: Set.Countable.mono
goal_form: intro ht h
---

# Intro

**Definition.** For a subset `s : Set α`, Lean writes `s.Countable`. A subset of a countable set
is countable:

```
Set.Countable.mono (h : s ⊆ t) (ht : t.Countable) : s.Countable
```

> “mono” is short for *monotone*: smaller sets stay countable.
-/

/-- A subset of a countable set is countable. -/
theorem countable_subset {α : Type} (s t : Set α) :
    t.Countable → s ⊆ t → s.Countable := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro ht h`."
  intro ht h
  hint "`s` sits inside a countable set. Which closure property fits?"
  hint (hidden := true) "`Set.Countable.mono` takes the inclusion first, then the countable set."
  hint (hidden := true) "Try `exact Set.Countable.mono h ht`."
  exact Set.Countable.mono h ht

/-!
# Conclusion

So the primes and the perfect squares are countable, being subsets of `ℕ`.

# On paper
Since $t$ is countable there is an injection $g : t \to \mathbb{N}$. Because $s \subseteq t$, the restriction of $g$ to $s$ is a function $s \to \mathbb{N}$, and it is still injective. Hence $s$ is countable.
-/
