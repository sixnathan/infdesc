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
id: orders.distributive
title: Distributive lattices
new_theorems: inf_sup_left inf_sup_right sup_inf_left
new_definitions: DistribLattice
disabled_tactics: simp
---

# Intro

For sets, $\cap$ distributes over $\cup$ and vice versa. Not every lattice behaves like this.
Those that do are **distributive lattices**, `[DistribLattice α]` in Lean. The laws are

* `inf_sup_left : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c`;
* `inf_sup_right : (a ⊔ b) ⊓ c = a ⊓ c ⊔ b ⊓ c`;
* `sup_inf_left : a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c)`.

(Lean reads `⊓` as binding tighter than `⊔`, like `*` and `+`.)

Show that $a$ can be factored out of three terms.
-/

/-- In a distributive lattice, $(a \sqcap b) \sqcup (a \sqcap c) \sqcup (a \sqcap d) = a \sqcap (b \sqcup c \sqcup d)$. -/
theorem orders_distributive {α : Type} [DistribLattice α] (a b c d : α) :
    (a ⊓ b) ⊔ (a ⊓ c) ⊔ (a ⊓ d) = a ⊓ (b ⊔ c ⊔ d) := by
  hint "Which side is easier to change: expand the right, or factor the left?"
  hint (hidden := true) "Expand the right-hand side: rewriting with `inf_sup_left` splits
  `a ⊓ (_ ⊔ d)`. Do it twice."
  hint (hidden := true) "Try `rw [inf_sup_left, inf_sup_left]`."
  rw [inf_sup_left, inf_sup_left]

/-!
# Conclusion

`rw` rewrote the first match it found, which was the outermost `a ⊓ ((b ⊔ c) ⊔ d)`. The second
rewrite then handled `a ⊓ (b ⊔ c)`.
-/
