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
goal_form: intro h1 h2
---

# Intro

**Definition.** A *Boolean algebra*, `[BooleanAlgebra α]`, is a distributive lattice with a least
element $\bot$, a greatest element $\top$, and a *complement* $a^c$ of each $a$:
$$a \sqcap a^c = \bot, \qquad a \sqcup a^c = \top.$$
Power sets are examples, and so is `Prop`, with `False`, `True` and `¬`.

```
inf_compl_eq_bot : a ⊓ aᶜ = ⊥
sup_compl_eq_top : a ⊔ aᶜ = ⊤
inf_top_eq : a ⊓ ⊤ = a
```

Type `\compl` for ᶜ, `\bot` for ⊥ and `\top` for ⊤.
-/

/-- In a Boolean algebra, if $a \sqcap b = \bot$ and $a \sqcup b = \top$ then $b = a^c$. -/
theorem orders_complement_unique {α : Type} [BooleanAlgebra α] (a b : α) :
    a ⊓ b = ⊥ → a ⊔ b = ⊤ → b = aᶜ := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint "Chain from `b` to `aᶜ` with `calc`. Start with `b = b ⊓ ⊤`."
  hint (hidden := true) "The chain: `b = b ⊓ ⊤ = b ⊓ (a ⊔ aᶜ) = (b ⊓ a) ⊔ (b ⊓ aᶜ) = (aᶜ ⊓ a) ⊔ (aᶜ ⊓ b) = aᶜ ⊓ (a ⊔ b) = aᶜ`."
  hint (hidden := true) "Try `calc b = b ⊓ ⊤ := by ...`, one step per line."
  calc b = b ⊓ ⊤ := by
        hint (hidden := true) "Try `rw [inf_top_eq]`."
        rw [inf_top_eq]
    _ = b ⊓ (a ⊔ aᶜ) := by
        hint (hidden := true) "Try `rw [sup_compl_eq_top]`."
        rw [sup_compl_eq_top]
    _ = (b ⊓ a) ⊔ (b ⊓ aᶜ) := by
        hint (hidden := true) "Try `rw [inf_sup_left]`."
        rw [inf_sup_left]
    _ = (aᶜ ⊓ a) ⊔ (aᶜ ⊓ b) := by
        hint "Make `b ⊓ a` (via `{h1}`) and `aᶜ ⊓ a` into `⊥`. Swap `b ⊓ aᶜ`."
        hint (hidden := true) "Try `rw [inf_comm b a, {h1}, inf_comm aᶜ a, inf_compl_eq_bot, inf_comm b aᶜ]`."
        rw [inf_comm b a, h1, inf_comm aᶜ a, inf_compl_eq_bot, inf_comm b aᶜ]
    _ = aᶜ ⊓ (a ⊔ b) := by
        hint (hidden := true) "Try `rw [inf_sup_left]`."
        rw [inf_sup_left]
    _ = aᶜ := by
        hint (hidden := true) "Try `rw [{h2}, inf_top_eq]`."
        rw [h2, inf_top_eq]

/-!
# Conclusion

To show an element is the complement of `a`, check two equations. Your inventory now has this as
`eq_compl_of_inf_sup`.

# On paper
Using $⊤ = a ⊔ a^c$, distributivity, and $b ⊓ a = a ⊓ b = ⊥ = a ⊓ a^c$, we compute
$$b = b ⊓ ⊤ = b ⊓ (a ⊔ a^c) = (b ⊓ a) ⊔ (b ⊓ a^c) = (a^c ⊓ a) ⊔ (a^c ⊓ b) = a^c ⊓ (a ⊔ b) = a^c ⊓ ⊤ = a^c.$$
The fourth step replaces $b ⊓ a$ by the equal element $a^c ⊓ a$ (both are $⊥$) and swaps $b ⊓ a^c$; the fifth is distributivity read backwards; the sixth uses $a ⊔ b = ⊤$.
-/
