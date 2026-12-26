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
id: finite-sets.push-cast
title: Pushing casts inwards
new_tactics: push_cast
new_theorems: Finset.card_insert_of_notMem
goal_form: intro ha
---

# Intro

Adding a new element raises the size by one:

```
Finset.card_insert_of_notMem : a ∉ s → (insert a s).card = s.card + 1
```

`insert a s` is `{a} ∪ s`. The tactic `push_cast` pushes casts inwards through `+`, `*` and
friends: `↑(m + 1)` becomes `↑m + 1`.
-/

/-- If $a \notin s$ then $|\{a\} \cup s| - 1 = |s|$ (computed in $\mathbb{Z}$). -/
theorem finite_sets_push_cast (s : Finset ℕ) (a : ℕ) :
    a ∉ s → ((insert a s).card : ℤ) - 1 = s.card := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro ha`."
  intro ha
  hint "What is the size of `insert a s`?"
  hint (hidden := true) "`Finset.card_insert_of_notMem ha` computes it."
  hint (hidden := true) "Try `rw [Finset.card_insert_of_notMem ha]`."
  rw [Finset.card_insert_of_notMem ha]
  hint "The cast `↑(s.card + 1)` covers a whole sum."
  hint (hidden := true) "Push it inside the sum with the new tactic."
  hint (hidden := true) "Try `push_cast`."
  push_cast
  hint "What is left is algebra in `ℤ`."
  hint (hidden := true) "Try `ring`."
  ring

/-!
# Conclusion

Three cast tactics: `norm_cast` moves back to `ℕ`, `exact_mod_cast h` closes a goal up to casts,
and `push_cast` pushes casts inwards so `ring` can work in `ℤ`.

# On paper
Since $a \notin s$, the sets $\{a\}$ and $s$ are disjoint, so by the addition principle $|\{a\} \cup s| = |s| + 1$. Computing in $\mathbb{Z}$, $|\{a\} \cup s| - 1 = (|s| + 1) - 1 = |s|$.
-/
