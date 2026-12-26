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
id: probability.mono
title: Bigger events are likelier
new_theorems: prob_compl div_le_div_of_nonneg_right
disabled_tactics: simp norm_num field_simp
goal_form: intro h
---

# Intro

If $A \subseteq B$, then whenever $A$ happens so does $B$, and $\mathbb{P}[A] \le \mathbb{P}[B]$.
The denominators agree, so compare numerators:

```
div_le_div_of_nonneg_right : a ≤ b → 0 ≤ c → a / c ≤ b / c
Finset.card_le_card : A ⊆ B → A.card ≤ B.card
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

/-- Proved in an earlier level. -/
lemma prob_union_of_disjoint {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) (h : Disjoint A B) :
    prob (A ∪ B) = prob A + prob B := by
  unfold prob
  rw [Finset.card_union_of_disjoint h]
  push_cast
  rw [add_div]

/-- Proved in an earlier level. -/
lemma prob_compl {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (A : Finset Ω) : prob Aᶜ = 1 - prob A := by
  have h := Finset.card_compl_add_card A
  have h' : (Aᶜ.card : ℚ) = Fintype.card Ω - A.card := by
    have h2 : (Aᶜ.card : ℚ) + A.card = Fintype.card Ω := by exact_mod_cast h
    linarith
  unfold prob
  rw [h', sub_div, div_self]
  exact_mod_cast Fintype.card_ne_zero

/-- If $A \subseteq B$ then $\mathbb{P}[A] \le \mathbb{P}[B]$. -/
theorem probability_mono {Ω : Type} [Fintype Ω] {A B : Finset Ω} :
    A ⊆ B → prob A ≤ prob B := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Same denominator on both sides. How do you compare the fractions?"
  hint (hidden := true) "Try `unfold prob`, then `apply div_le_div_of_nonneg_right`."
  unfold prob
  apply div_le_div_of_nonneg_right
  · hint "Compare the numerators: a subset has no more elements."
    hint (hidden := true) "Try `exact_mod_cast Finset.card_le_card {h}`."
    exact_mod_cast Finset.card_le_card h
  · hint "The denominator is a cast of a natural number."
    hint (hidden := true) "Try `positivity`."
    positivity

/-!
# Conclusion

Monotonicity alone gives $\mathbb{P}[\varnothing] \le \mathbb{P}[A] \le \mathbb{P}[\Omega]$,
the bounds of the earlier levels.

# On paper
Suppose $A \subseteq B$. Then $|A| \le |B|$, since a subset of a finite set has no more elements than the set. Dividing both sides by $|\Omega| > 0$ gives $\mathbb{P}[A] = |A| / |\Omega| \le |B| / |\Omega| = \mathbb{P}[B]$.
-/
