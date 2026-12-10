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
id: orders.cancellation
title: Cancellation
disabled_tactics: simp
blocked_theorems: eq_of_inf_eq_sup_eq
---

# Intro

In a distributive lattice you can cancel: if $a \sqcap b = a \sqcap c$ and $a \sqcup b = a \sqcup c$,
then $b = c$. (In the non-distributive "diamond" lattice this fails, so distributivity really is
needed.)

Recall that a chain of equalities is written with `calc`, each step with its own proof:

    calc x = y := by ...
      _ = z := by ...
-/

/-- In a distributive lattice, if $a \sqcap b = a \sqcap c$ and $a \sqcup b = a \sqcup c$ then $b = c$. -/
theorem orders_cancellation {α : Type} [DistribLattice α] (a b c : α) (h1 : a ⊓ b = a ⊓ c)
    (h2 : a ⊔ b = a ⊔ c) : b = c := by
  hint "Strategy: a `calc` chain of equalities from `b` to `c`, where each step is one or two
  rewrites with absorption (`inf_sup_self`), commutativity, distributivity or a hypothesis. How
  can absorption bring `a` into the picture?"
  hint (hidden := true) "The chain: `b = b ⊓ (a ⊔ b) = b ⊓ (a ⊔ c) = (b ⊓ a) ⊔ (b ⊓ c) =
  (a ⊓ c) ⊔ (b ⊓ c) = (a ⊔ b) ⊓ c = (a ⊔ c) ⊓ c = c`."
  hint (hidden := true) "Type it as `calc b = b ⊓ (a ⊔ b) := by ...`, then one line
  `_ = ... := by ...` per further step, and fill in the steps one at a time."
  calc b = b ⊓ (a ⊔ b) := by
        hint "Absorption is stated for `b ⊓ (b ⊔ a)`. Swap with `sup_comm a b` first."
        hint (hidden := true) "Try `rw [sup_comm a b, inf_sup_self]`."
        rw [sup_comm a b, inf_sup_self]
    _ = b ⊓ (a ⊔ c) := by
        hint "Which hypothesis mentions `a ⊔ b`?"
        hint (hidden := true) "`rw [{h2}]`"
        rw [h2]
    _ = (b ⊓ a) ⊔ (b ⊓ c) := by
        hint "Distribute."
        hint (hidden := true) "`rw [inf_sup_left]`"
        rw [inf_sup_left]
    _ = (a ⊓ c) ⊔ (b ⊓ c) := by
        hint "Swap `b ⊓ a` into `a ⊓ b`, then use `{h1}`."
        hint (hidden := true) "Try `rw [inf_comm b a, {h1}]`."
        rw [inf_comm b a, h1]
    _ = (a ⊔ b) ⊓ c := by
        hint "Factor `c` out, right-hand side first."
        hint (hidden := true) "`rw [inf_sup_right]`"
        rw [inf_sup_right]
    _ = (a ⊔ c) ⊓ c := by
        hint (hidden := true) "`rw [{h2}]`"
        rw [h2]
    _ = c := by
        hint "Rearrange into the shape of `inf_sup_self`."
        hint (hidden := true) "Try `rw [inf_comm, sup_comm a c, inf_sup_self]`."
        rw [inf_comm, sup_comm a c, inf_sup_self]

/-!
# Conclusion

Each `_ = ... := by ...` line of a `calc` is its own small goal, so long equational arguments
stay readable.
-/
