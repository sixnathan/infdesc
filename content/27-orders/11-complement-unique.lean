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
id: orders.complement-unique
title: Complements are unique
new_theorems: inf_compl_eq_bot sup_compl_eq_top inf_top_eq
new_definitions: BooleanAlgebra
disabled_tactics: simp
blocked_theorems: compl_unique IsCompl.eq_compl
---

# Intro

A **Boolean algebra** is a distributive lattice with a least element $\bot$, a greatest element
$\top$, and a **complement** $a^c$ for each $a$, satisfying
$$a \sqcap a^c = \bot, \qquad a \sqcup a^c = \top.$$
Examples: the power set of a set (with $\varnothing$, the whole set, and set complement), and the
truth values `Prop` (with `False`, `True` and `¬`). In Lean: `[BooleanAlgebra α]`, with

* `inf_compl_eq_bot : a ⊓ aᶜ = ⊥`;
* `sup_compl_eq_top : a ⊔ aᶜ = ⊤`;
* `inf_top_eq : a ⊓ ⊤ = a`.

Show that complements are **unique**: any $b$ that behaves like a complement of $a$ *is* $a^c$.
The chain:
$$b = b \sqcap \top = b \sqcap (a \sqcup a^c) = (b \sqcap a) \sqcup (b \sqcap a^c) = (a^c \sqcap a) \sqcup (a^c \sqcap b) = a^c \sqcap (a \sqcup b) = a^c.$$
In the fourth step $b \sqcap a = \bot = a^c \sqcap a$; the rest is commutativity.

    calc b = b ⊓ ⊤ := by ...
      _ = b ⊓ (a ⊔ aᶜ) := by ...
      _ = (b ⊓ a) ⊔ (b ⊓ aᶜ) := by ...
      _ = (aᶜ ⊓ a) ⊔ (aᶜ ⊓ b) := by ...
      _ = aᶜ ⊓ (a ⊔ b) := by ...
      _ = aᶜ := by ...
-/

/-- In a Boolean algebra, if $a \sqcap b = \bot$ and $a \sqcup b = \top$ then $b = a^c$. -/
theorem orders_complement_unique {α : Type} [BooleanAlgebra α] (a b : α) (h1 : a ⊓ b = ⊥)
    (h2 : a ⊔ b = ⊤) : b = aᶜ := by
  hint "Write the `calc` chain from the introduction."
  calc b = b ⊓ ⊤ := by rw [inf_top_eq]
    _ = b ⊓ (a ⊔ aᶜ) := by rw [sup_compl_eq_top]
    _ = (b ⊓ a) ⊔ (b ⊓ aᶜ) := by rw [inf_sup_left]
    _ = (aᶜ ⊓ a) ⊔ (aᶜ ⊓ b) := by
        hint "Turn `b ⊓ a` into `⊥` (via `{h1}`) and `aᶜ ⊓ a` into `⊥` (via `inf_compl_eq_bot`), and
        swap `b ⊓ aᶜ`."
        hint (hidden := true) "Try `rw [inf_comm b a, {h1}, inf_comm aᶜ a, inf_compl_eq_bot, inf_comm b aᶜ]`."
        rw [inf_comm b a, h1, inf_comm aᶜ a, inf_compl_eq_bot, inf_comm b aᶜ]
    _ = aᶜ ⊓ (a ⊔ b) := by rw [inf_sup_left]
    _ = aᶜ := by rw [h2, inf_top_eq]

/-!
# Conclusion

So in a Boolean algebra, to show some element is the complement of `a`, check the two equations.
This result is in your inventory as `eq_compl_of_inf_sup`, and the last two levels use it.
-/
