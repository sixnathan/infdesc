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
id: orders.de-morgan
title: "Boss: De Morgan's law"
new_theorems: inf_assoc sup_assoc inf_left_comm bot_inf_eq inf_bot_eq sup_bot_eq sup_top_eq
disabled_tactics: simp
blocked_theorems: compl_sup compl_sup_distrib
---

# Intro

In Chapter 1 you met De Morgan's laws for logic, and in Chapter 2 for sets. Both are instances
of one law in every Boolean algebra:
$$(a \sqcup b)^c = a^c \sqcap b^c.$$

Strategy: by uniqueness of complements, it is enough to show that $a^c \sqcap b^c$ is a
complement of $a \sqcup b$:

1. `h1 : (a ⊔ b) ⊓ (aᶜ ⊓ bᶜ) = ⊥`. Distribute (`inf_sup_right`) to get
   $(a \sqcap (a^c \sqcap b^c)) \sqcup (b \sqcap (a^c \sqcap b^c))$. In each piece, regroup so
   that an element meets its own complement, and collapse with the $\bot$ laws.
2. `h2 : (a ⊔ b) ⊔ (aᶜ ⊓ bᶜ) = ⊤`. Distribute the other way (`sup_inf_left`), regroup so that
   $a \sqcup a^c$ and $b \sqcup b^c$ appear, and collapse with the $\top$ laws.
3. `exact (eq_compl_of_inf_sup h1 h2).symm`.

Regrouping lemmas, newly in your inventory:

* `inf_assoc : a ⊓ b ⊓ c = a ⊓ (b ⊓ c)`, `sup_assoc : a ⊔ b ⊔ c = a ⊔ (b ⊔ c)`;
* `inf_left_comm : a ⊓ (b ⊓ c) = b ⊓ (a ⊓ c)`;
* `bot_inf_eq : ⊥ ⊓ a = ⊥`, `inf_bot_eq : a ⊓ ⊥ = ⊥`, `sup_bot_eq : a ⊔ ⊥ = a`,
  `sup_top_eq : a ⊔ ⊤ = ⊤`.

Take it one rewrite at a time and watch the goal.
-/

/-- Complements are unique (proved in the previous level). -/
lemma eq_compl_of_inf_sup {α : Type} [BooleanAlgebra α] {a b : α} (h1 : a ⊓ b = ⊥) (h2 : a ⊔ b = ⊤) :
    b = aᶜ := by
  calc b = b ⊓ ⊤ := by rw [inf_top_eq]
    _ = b ⊓ (a ⊔ aᶜ) := by rw [sup_compl_eq_top]
    _ = (b ⊓ a) ⊔ (b ⊓ aᶜ) := by rw [inf_sup_left]
    _ = (aᶜ ⊓ a) ⊔ (aᶜ ⊓ b) := by rw [inf_comm b a, h1, inf_comm aᶜ a, inf_compl_eq_bot, inf_comm b aᶜ]
    _ = aᶜ ⊓ (a ⊔ b) := by rw [inf_sup_left]
    _ = aᶜ := by rw [h2, inf_top_eq]

/-- De Morgan's law in a Boolean algebra: $(a \sqcup b)^c = a^c \sqcap b^c$. -/
theorem orders_de_morgan {α : Type} [BooleanAlgebra α] (a b : α) : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ := by
  hint "First the infimum equation `h1 : (a ⊔ b) ⊓ (aᶜ ⊓ bᶜ) = ⊥`."
  have h1 : (a ⊔ b) ⊓ (aᶜ ⊓ bᶜ) = ⊥ := by
    hint "Distribute with `rw [inf_sup_right]`, then regroup the first piece with `← inf_assoc`."
    hint (hidden := true) "Try `rw [inf_sup_right, ← inf_assoc, inf_compl_eq_bot, bot_inf_eq,
    inf_left_comm, inf_compl_eq_bot, inf_bot_eq, sup_bot_eq]`."
    rw [inf_sup_right, ← inf_assoc, inf_compl_eq_bot, bot_inf_eq, inf_left_comm, inf_compl_eq_bot,
      inf_bot_eq, sup_bot_eq]
  hint "Now the supremum equation `h2 : (a ⊔ b) ⊔ (aᶜ ⊓ bᶜ) = ⊤`."
  have h2 : (a ⊔ b) ⊔ (aᶜ ⊓ bᶜ) = ⊤ := by
    hint "Distribute with `rw [sup_inf_left]`. Then bring `a` next to `aᶜ` in the first piece
    (`sup_comm a b`, `sup_assoc`) and collapse."
    hint (hidden := true) "Try `rw [sup_inf_left, sup_comm a b, sup_assoc, sup_compl_eq_top,
    sup_top_eq, sup_comm b a, sup_assoc, sup_compl_eq_top, sup_top_eq, inf_top_eq]`."
    rw [sup_inf_left, sup_comm a b, sup_assoc, sup_compl_eq_top, sup_top_eq, sup_comm b a,
      sup_assoc, sup_compl_eq_top, sup_top_eq, inf_top_eq]
  hint "Finish with uniqueness of complements."
  hint (hidden := true) "Try `exact (eq_compl_of_inf_sup {h1} {h2}).symm`."
  exact (eq_compl_of_inf_sup h1 h2).symm

/-!
# Conclusion

World complete! One proof, and you get De Morgan's law for sets, for propositions, for finsets
and for every other Boolean algebra. That economy is the point of abstraction. The dual law
$(a \sqcap b)^c = a^c \sqcup b^c$ has the mirror-image proof.
-/
