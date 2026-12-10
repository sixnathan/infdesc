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
id: orders.sets
title: Sets form a lattice
disabled_tactics: simp
blocked_theorems: inf_le_sup
---

# Intro

Everything so far holds in *every* lattice. The motivating example is `Set α`, ordered by
$\subseteq$. There `≤` *is* `⊆`, `⊔` *is* `∪` and `⊓` *is* `∩`, by definition. So you can prove
lattice statements about sets by chasing elements, as in the sets world.

Show $s \sqcap t \le s \sqcup t$ that way.
-/

/-- For sets, $s \sqcap t \le s \sqcup t$. -/
theorem orders_sets {α : Type} (s t : Set α) : s ⊓ t ≤ s ⊔ t := by
  hint "`≤` between sets means `⊆`. How do you start a subset proof?"
  hint (hidden := true) "Introduce an element: `intro x hx` works straight away, because `≤`
  unfolds to `⊆`."
  intro x hx
  hint "`{hx}` says `x ∈ s ∩ t`, and the goal is `x ∈ s ∪ t`. Which side of the union will you
  aim for?"
  hint (hidden := true) "Go left and use the first half of `{hx}`."
  hint (hidden := true) "Try `left` and then `exact {hx}.1`."
  left
  exact hx.1

/-!
# Conclusion

The abstract proof also works: `le_trans inf_le_left le_sup_left`. Lattice theory proves facts
about sets, about divisibility, about propositions (where `⊔` is `∨`) all at once.
-/
