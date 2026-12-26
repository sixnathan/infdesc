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
id: finite-sets.norm-cast
title: Sizes as integers
new_tactics: norm_cast
goal_form: intro h
---

# Intro

Sizes live in `ℕ`, where `3 - 5 = 0`. To compute in `ℤ`, write `(s.card : ℤ)`. Lean shows this
*cast* as `↑s.card`. A statement about casts usually means the same as the one without them, and

```
norm_cast
```

removes the casts from the goal, moving it back to `ℕ`.
-/

/-- If $s \subseteq t$ then $|s| \le |t|$, read as integers. -/
theorem finite_sets_norm_cast (s t : Finset ℕ) :
    s ⊆ t → (s.card : ℤ) ≤ t.card := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "The casts are in the way."
  hint (hidden := true) "Remove them with the new tactic."
  hint (hidden := true) "Try `norm_cast`."
  norm_cast
  hint "Which theorem compares the sizes of a subset and its superset?"
  hint (hidden := true) "Try `exact Finset.card_le_card h`."
  exact Finset.card_le_card h

/-!
# On paper
Since $s \subseteq t$, the inclusion is an injection, so $|s| \le |t|$ as natural numbers. Inequalities between natural numbers remain true when they are regarded as integers, so $|s| \le |t|$ in $\mathbb{Z}$ too.
-/
