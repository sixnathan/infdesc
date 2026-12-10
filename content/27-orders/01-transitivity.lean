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
id: orders.transitivity
title: Chains of inequalities
new_theorems: le_trans
new_definitions: PartialOrder
disabled_tactics: simp
blocked_theorems: le_imp_le_of_le_of_le ge_imp_ge_of_le_of_le
---

# Intro

A **partial order** on a type `α` is a relation `≤` with three properties:

* reflexivity: `a ≤ a`;
* antisymmetry: `a ≤ b → b ≤ a → a = b`;
* transitivity: `a ≤ b → b ≤ c → a ≤ c`.

In Lean, `[PartialOrder α]` says that `α` comes with such a relation. Transitivity is the lemma

    le_trans : a ≤ b → b ≤ c → a ≤ c

so `le_trans h1 h2` is a proof of `a ≤ c` whenever `h1 : a ≤ b` and `h2 : b ≤ c`.
-/

/-- In a partial order, $a \le b \le c \le d$ implies $a \le d$. -/
theorem orders_transitivity {α : Type} [PartialOrder α] (a b c d : α) (h1 : a ≤ b) (h2 : b ≤ c)
    (h3 : c ≤ d) : a ≤ d := by
  hint "Go from `a` to `d` one step at a time."
  hint (hidden := true) "Chain two uses of `le_trans`. `le_trans {h1} {h2}` proves `a ≤ c`."
  hint (hidden := true) "Try `exact le_trans (le_trans {h1} {h2}) {h3}`."
  exact le_trans (le_trans h1 h2) h3

/-!
# Conclusion

You could also have worked backwards: `apply le_trans h1` leaves `b ≤ d`, and so on. Either way,
transitivity is what lets you string inequalities together.
-/
