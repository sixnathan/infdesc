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
id: orders.le-iff-sup
title: Order from the supremum
new_theorems: sup_inf_self inf_sup_self
disabled_tactics: simp
blocked_theorems: sup_eq_right
---

# Intro

In a lattice, the order can be recovered from $\sqcup$ alone:
$$a \le b \iff a \sqcup b = b.$$
(The book uses this to show that a lattice could equally be defined as a set with two operations
satisfying certain equations.)

Prove both directions.
-/

/-- In a lattice, $a \le b$ if and only if $a \sqcup b = b$. -/
theorem orders_le_iff_sup {α : Type} [Lattice α] (a b : α) : a ≤ b ↔ a ⊔ b = b := by
  hint "Two directions."
  hint (hidden := true) "Split the `↔` with `constructor`."
  constructor
  · hint (hidden := true) "`intro h`"
    intro h
    hint "An equation in a lattice: show each side is below the other."
    hint (hidden := true) "Antisymmetry: `a ⊔ b ≤ b` holds because both `a` and `b` are below `b`,
    and `b ≤ a ⊔ b` always holds."
    hint (hidden := true) "Try `exact LE.le.antisymm (sup_le {h} le_rfl) le_sup_right`."
    exact LE.le.antisymm (sup_le h le_rfl) le_sup_right
  · hint (hidden := true) "`intro h`"
    intro h
    hint "Can you use `{h}` to rewrite the goal into something you know?"
    hint (hidden := true) "Replace `b` in the goal by `a ⊔ b`, rewriting backwards with `{h}`."
    hint (hidden := true) "`rw [← {h}]`"
    rw [← h]
    hint (hidden := true) "`exact le_sup_left`"
    exact le_sup_left

/-!
# Conclusion

`rw [← h]` replaced every `b` in the goal by `a ⊔ b`, turning `a ≤ b` into `a ≤ a ⊔ b`.
-/
