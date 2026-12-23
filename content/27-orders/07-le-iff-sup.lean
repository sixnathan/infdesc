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
disabled_tactics: simp norm_num
blocked_theorems: sup_eq_right
---

# Intro

The order can be recovered from $\sqcup$ alone:
$$a \le b \iff a \sqcup b = b.$$

> The book uses this to define lattices by equations alone.
-/

/-- In a lattice, $a \le b$ if and only if $a \sqcup b = b$. -/
theorem orders_le_iff_sup {α : Type} [Lattice α] (a b : α) : a ≤ b ↔ a ⊔ b = b := by
  hint "Two directions."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint (hidden := true) "Try `intro h`."
    intro h
    hint "Show each side is below the other."
    hint (hidden := true) "`a ⊔ b ≤ b` since both are below `b`. `b ≤ a ⊔ b` always."
    hint (hidden := true) "Try `exact LE.le.antisymm (sup_le {h} le_rfl) le_sup_right`."
    exact LE.le.antisymm (sup_le h le_rfl) le_sup_right
  · hint (hidden := true) "Try `intro h`."
    intro h
    hint "Can `{h}` rewrite the goal into something you know?"
    hint (hidden := true) "Replace `b` by `a ⊔ b`, rewriting backwards with `{h}`."
    hint (hidden := true) "Try `rw [← {h}]`."
    rw [← h]
    hint (hidden := true) "Try `exact le_sup_left`."
    exact le_sup_left

/-!
# Conclusion

`rw [← h]` replaced every `b` in the goal, turning `a ≤ b` into `a ≤ a ⊔ b`.

# On paper
($\Rightarrow$) Suppose $a \le b$. Since also $b \le b$, the element $b$ is an upper bound of $a$ and $b$, so $a ⊔ b \le b$. On the other hand $b \le a ⊔ b$ always. By antisymmetry, $a ⊔ b = b$.

($\Leftarrow$) Suppose $a ⊔ b = b$. Since $a \le a ⊔ b$, substituting gives $a \le b$.
-/
