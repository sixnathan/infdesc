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

The motivating lattice is `Set α`, ordered by $\subseteq$. There `≤` is `⊆`, `⊔` is `∪` and `⊓` is
`∩`, by definition. So lattice statements about sets yield to element chasing, as in the sets
world.
-/

/-- For sets, $s \sqcap t \le s \sqcup t$. -/
theorem orders_sets {α : Type} (s t : Set α) : s ⊓ t ≤ s ⊔ t := by
  hint "`≤` between sets means `⊆`. How does a subset proof start?"
  hint (hidden := true) "`≤` unfolds to `⊆`. Try `intro x hx`."
  intro x hx
  hint "`{hx} : x ∈ s ∩ t`. Which side of the union will you aim for?"
  hint (hidden := true) "Go left, with the first half of `{hx}`."
  hint (hidden := true) "Try `left`, then `exact {hx}.1`."
  left
  exact hx.1

/-!
# Conclusion

The abstract proof works too: `le_trans inf_le_left le_sup_left`. It proves the fact for sets,
divisibility and propositions at once.

# On paper
In the lattice of subsets of $\alpha$, the order is $\subseteq$, the infimum is $\cap$ and the supremum is $\cup$. So we must show $s \cap t \subseteq s \cup t$. Let $x \in s \cap t$. Then in particular $x \in s$, so $x \in s \cup t$.
-/
