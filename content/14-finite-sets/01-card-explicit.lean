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
id: finite-sets.card-explicit
title: Counting by hand
new_definitions: Finset Finset.card
---

# Intro

**Definition.** A `Finset α` is a finite set of elements of `α`, written by listing them:
`({2, 3, 5, 7} : Finset ℕ)`. Its size, `|s|` on paper, is `s.card`.
-/

/-- The set $\{2, 3, 5, 7\}$ has exactly $4$ elements. -/
theorem finite_sets_card_explicit : ({2, 3, 5, 7} : Finset ℕ).card = 4 := by
  hint "The set is listed explicitly. Lean can count it itself."
  hint (hidden := true) "Counting is computation: `rfl` or `decide`."
  hint (hidden := true) "Try `rfl`."
  rfl

/-!
# Conclusion

Computation only counts sets written out explicitly. Repeats don't count:
`({1, 1, 2} : Finset ℕ).card = 2`.

# On paper
The elements $2, 3, 5, 7$ are pairwise distinct, so $1 \mapsto 2$, $2 \mapsto 3$, $3 \mapsto 5$, $4 \mapsto 7$ is a bijection $[4] \to \{2, 3, 5, 7\}$. Hence $|\{2, 3, 5, 7\}| = 4$.
-/
