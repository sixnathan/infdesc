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
id: orders.inf
title: Greatest lower bounds
new_theorems: inf_le_left inf_le_right le_inf sup_comm inf_comm
disabled_tactics: simp
---

# Intro

The infimum $a \sqcap b$ is the greatest lower bound, the mirror image of the supremum:

```
inf_le_left : a ⊓ b ≤ a
inf_le_right : a ⊓ b ≤ b
le_inf : a ≤ b → a ≤ c → a ≤ b ⊓ c
```

Type `\inf` for ⊓.
-/

/-- In a lattice, $a \sqcap (b \sqcap c) \le (a \sqcap b) \sqcap c$. -/
theorem orders_inf {α : Type} [Lattice α] (a b c : α) : a ⊓ (b ⊓ c) ≤ (a ⊓ b) ⊓ c := by
  hint "The right side is a greatest lower bound. How do you get below it?"
  hint (hidden := true) "Get below both parts. Try `apply le_inf`."
  apply le_inf
  · hint "Again an infimum on the right."
    hint (hidden := true) "Try `apply le_inf`."
    apply le_inf
    · hint "Which `inf_le` lemma is this?"
      hint (hidden := true) "Try `exact inf_le_left`."
      exact inf_le_left
    · hint "No single lemma does this. Pass through something in between."
      hint (hidden := true) "`a ⊓ (b ⊓ c) ≤ b ⊓ c ≤ b`. Chain with `le_trans`."
      hint (hidden := true) "Try `exact le_trans inf_le_right inf_le_left`."
      exact le_trans inf_le_right inf_le_left
  · hint "Pass through the middle again."
    hint (hidden := true) "`a ⊓ (b ⊓ c) ≤ b ⊓ c ≤ c`."
    hint (hidden := true) "Try `exact le_trans inf_le_right inf_le_right`."
    exact le_trans inf_le_right inf_le_right

/-!
# Conclusion

The other half is symmetric, so $\sqcap$ is associative. So is $\sqcup$.

# On paper
Write $m = a ⊓ (b ⊓ c)$. Since $(a ⊓ b) ⊓ c$ is the greatest lower bound of $a ⊓ b$ and $c$, it suffices to show $m \le a ⊓ b$ and $m \le c$. For $m \le a ⊓ b$ it suffices, for the same reason, to show $m \le a$ and $m \le b$.

Now $m \le a$ because $m$ is a lower bound of $a$ and $b ⊓ c$. Also $m \le b ⊓ c$, and $b ⊓ c \le b$ and $b ⊓ c \le c$, so $m \le b$ and $m \le c$ by transitivity.
-/
