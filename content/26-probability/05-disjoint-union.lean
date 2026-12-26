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
id: probability.disjoint-union
title: Adding disjoint events
new_theorems: prob_le_one add_div
disabled_tactics: simp norm_num field_simp
goal_form: intro h
---

# Intro

Events that cannot happen together are *disjoint*, and for them
$$\mathbb{P}[A \cup B] = \mathbb{P}[A] + \mathbb{P}[B].$$
This is the counting world's sum principle, divided by $|\Omega|$. A fraction splits with

```
add_div : (a + b) / c = a / c + b / c
```
-/

/-- The uniform probability of an event `A` in a finite sample space `Ω`: the fraction of
outcomes that lie in `A`. -/
def prob {Ω : Type} [Fintype Ω] (A : Finset Ω) : ℚ := A.card / Fintype.card Ω

/-- Proved in an earlier level. -/
lemma prob_univ {Ω : Type} [Fintype Ω] [Nonempty Ω] : prob (Finset.univ : Finset Ω) = 1 := by
  unfold prob
  rw [Finset.card_univ]
  apply div_self
  exact_mod_cast Fintype.card_ne_zero

/-- Proved in an earlier level. -/
lemma prob_empty {Ω : Type} [Fintype Ω] : prob (∅ : Finset Ω) = 0 := by
  unfold prob
  rw [Finset.card_empty]
  push_cast
  rw [zero_div]

/-- Proved in an earlier level. -/
lemma prob_nonneg {Ω : Type} [Fintype Ω] (A : Finset Ω) : 0 ≤ prob A := by
  unfold prob
  positivity

/-- Proved in an earlier level. -/
lemma prob_le_one {Ω : Type} [Fintype Ω] (A : Finset Ω) : prob A ≤ 1 := by
  unfold prob
  apply div_le_one_of_le₀
  · exact_mod_cast Finset.card_le_univ A
  · positivity

/-- If $A$ and $B$ are disjoint then $\mathbb{P}[A \cup B] = \mathbb{P}[A] + \mathbb{P}[B]$. -/
theorem probability_disjoint_union {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) :
    Disjoint A B → prob (A ∪ B) = prob A + prob B := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Look inside `prob`. How many outcomes does `A ∪ B` have?"
  hint (hidden := true) "Unfold `prob`, then use `Finset.card_union_of_disjoint {h}`."
  hint (hidden := true) "Try `unfold prob`, then `rw [Finset.card_union_of_disjoint {h}]`."
  unfold prob
  rw [Finset.card_union_of_disjoint h]
  hint "The cast `↑(A.card + B.card)` is in the way."
  hint (hidden := true) "Try `push_cast`."
  push_cast
  hint "Split the fraction."
  hint (hidden := true) "Try `rw [add_div]`."
  rw [add_div]

/-!
# Conclusion

This is the book's additivity axiom. Most rules from here on follow from the axioms, without
counting.

# On paper
Suppose $A$ and $B$ are disjoint. By the addition principle, $|A \cup B| = |A| + |B|$. Dividing by $|\Omega|$,
$$\mathbb{P}[A \cup B] = \frac{|A| + |B|}{|\Omega|} = \frac{|A|}{|\Omega|} + \frac{|B|}{|\Omega|} = \mathbb{P}[A] + \mathbb{P}[B].$$
-/
