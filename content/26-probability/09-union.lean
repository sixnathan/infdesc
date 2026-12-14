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
id: probability.union
title: Inclusion–exclusion for events
new_theorems: prob_split Finset.inter_comm
disabled_tactics: field_simp
---

# Intro

For events that may overlap,
$$\mathbb{P}[A \cup B] = \mathbb{P}[A] + \mathbb{P}[B] - \mathbb{P}[A \cap B].$$
The book derives this from the axioms, and so can you. Intersections commute:

```
Finset.inter_comm : s ∩ t = t ∩ s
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

/-- Proved in an earlier level. -/
lemma prob_mono {Ω : Type} [Fintype Ω] {A B : Finset Ω} (h : A ⊆ B) : prob A ≤ prob B := by
  unfold prob
  apply div_le_div_of_nonneg_right
  · exact_mod_cast Finset.card_le_card h
  · positivity

/-- Proved in an earlier level. -/
lemma prob_split {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) :
    prob A = prob (A ∩ B) + prob (A ∩ Bᶜ) := by
  have e : A = (A ∩ B) ∪ (A ∩ Bᶜ) := by
    ext x
    simp
    tauto
  have d : Disjoint (A ∩ B) (A ∩ Bᶜ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp at hx hx'
    exact hx'.2 hx.2
  rw [← prob_union_of_disjoint _ _ d, ← e]

/-- $\mathbb{P}[A \cup B] = \mathbb{P}[A] + \mathbb{P}[B] - \mathbb{P}[A \cap B]$. -/
theorem probability_union {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) :
    prob (A ∪ B) = prob A + prob B - prob (A ∩ B) := by
  hint "Can you write `A ∪ B` as a union of two disjoint events?"
  hint (hidden := true) "First prove `A ∪ B = A ∪ (B ∩ Aᶜ)`."
  hint (hidden := true) "Try `have e : A ∪ B = A ∪ (B ∩ Aᶜ) := by`, then `ext x`, `simp`, `tauto`."
  have e : A ∪ B = A ∪ (B ∩ Aᶜ) := by
    ext x
    simp
    tauto
  hint "Show that `A` and `B ∩ Aᶜ` are disjoint, as in the last level."
  hint (hidden := true) "Try `have d : Disjoint A (B ∩ Aᶜ) := by`, then `rw [Finset.disjoint_left]`,
  `intro x hx hx'`, `simp at hx'`, `exact hx'.2 hx`."
  have d : Disjoint A (B ∩ Aᶜ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp at hx'
    exact hx'.2 hx
  hint "Use `{e}` and additivity. How can `prob B` enter?"
  hint (hidden := true) "Split `prob B` with `prob_split B A`, then flip `B ∩ A`."
  hint (hidden := true) "Try `rw [{e}, prob_union_of_disjoint _ _ {d}, prob_split B A,
  Finset.inter_comm B A]`, then `ring`."
  rw [e, prob_union_of_disjoint _ _ d, prob_split B A, Finset.inter_comm B A]
  ring

/-!
# Conclusion

The alternating-sums world proved the counting version by counting. This proof used only the
axioms.

# On paper
An outcome of $A \cup B$ is either in $A$, or in $B$ but not in $A$, so $A \cup B = A \cup (B \cap A^c)$, and $A$ and $B \cap A^c$ are disjoint. By additivity, $\mathbb{P}[A \cup B] = \mathbb{P}[A] + \mathbb{P}[B \cap A^c]$. Splitting $B$ along $A$ gives $\mathbb{P}[B] = \mathbb{P}[B \cap A] + \mathbb{P}[B \cap A^c]$, so $\mathbb{P}[B \cap A^c] = \mathbb{P}[B] - \mathbb{P}[A \cap B]$. Substituting,
$$\mathbb{P}[A \cup B] = \mathbb{P}[A] + \mathbb{P}[B] - \mathbb{P}[A \cap B].$$
-/
