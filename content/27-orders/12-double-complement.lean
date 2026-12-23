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
id: orders.double-complement
title: The double complement
new_theorems: eq_compl_of_inf_sup
disabled_tactics: simp norm_num
blocked_theorems: compl_compl
---

# Intro

Uniqueness of complements, from the last level:

```
eq_compl_of_inf_sup : a ⊓ b = ⊥ → a ⊔ b = ⊤ → b = aᶜ
```

`h.symm` turns `h : x = y` into `y = x`.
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

/-- In a Boolean algebra, $a^{cc} = a$. -/
theorem orders_double_complement {α : Type} [BooleanAlgebra α] (a : α) : aᶜᶜ = a := by
  hint "`aᶜᶜ` complements `aᶜ`. Which other element should complement `aᶜ`?"
  hint (hidden := true) "Prove `aᶜ ⊓ a = ⊥` and `aᶜ ⊔ a = ⊤` first."
  hint (hidden := true) "Try `have h1 : aᶜ ⊓ a = ⊥ := by rw [inf_comm, inf_compl_eq_bot]`."
  have h1 : aᶜ ⊓ a = ⊥ := by rw [inf_comm, inf_compl_eq_bot]
  hint (hidden := true) "Try `have h2 : aᶜ ⊔ a = ⊤ := by rw [sup_comm, sup_compl_eq_top]`."
  have h2 : aᶜ ⊔ a = ⊤ := by rw [sup_comm, sup_compl_eq_top]
  hint "Now use uniqueness of complements."
  hint (hidden := true) "`eq_compl_of_inf_sup {h1} {h2} : a = aᶜᶜ`. Flip it."
  hint (hidden := true) "Try `exact (eq_compl_of_inf_sup {h1} {h2}).symm`."
  exact (eq_compl_of_inf_sup h1 h2).symm

/-!
# Conclusion

For sets, the complement of the complement of $A$ is $A$. For propositions, $\neg\neg p \iff p$:
classical logic.

# On paper
By uniqueness of complements, any $y$ with $x ⊓ y = ⊥$ and $x ⊔ y = ⊤$ equals $x^c$. Take $x = a^c$ and $y = a$. By commutativity and the defining equations of $a^c$, we have $a^c ⊓ a = a ⊓ a^c = ⊥$ and $a^c ⊔ a = a ⊔ a^c = ⊤$. Hence $a = (a^c)^c$.
-/
