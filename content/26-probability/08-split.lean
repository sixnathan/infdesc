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
id: probability.split
title: Splitting an event
new_theorems: prob_mono Finset.disjoint_left
disabled_tactics: field_simp
---

# Intro

$B$ cuts $A$ into two disjoint pieces, inside $B$ and outside:
$$\mathbb{P}[A] = \mathbb{P}[A \cap B] + \mathbb{P}[A \cap B^c].$$
This is the simplest case of the *law of total probability*. `simp` unfolds membership in `∩`,
`∪` and `ᶜ`, in the goal or in a hypothesis:

```
simp at hx
```

Type `\l` for ←.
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

/-- $\mathbb{P}[A] = \mathbb{P}[A \cap B] + \mathbb{P}[A \cap B^c]$. -/
theorem probability_split {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) :
    prob A = prob (A ∩ B) + prob (A ∩ Bᶜ) := by
  hint "Write `A` as a union of two disjoint pieces, then use additivity."
  hint (hidden := true) "First prove `A = (A ∩ B) ∪ (A ∩ Bᶜ)`."
  hint (hidden := true) "Try `have e : A = (A ∩ B) ∪ (A ∩ Bᶜ) := by`, then `ext x`, `simp`,
  `tauto`."
  have e : A = (A ∩ B) ∪ (A ∩ Bᶜ) := by
    ext x
    simp
    tauto
  hint "Show that the two pieces are disjoint."
  hint (hidden := true) "Try `have d : Disjoint (A ∩ B) (A ∩ Bᶜ) := by`, then
  `rw [Finset.disjoint_left]`, `intro x hx hx'`, `simp at hx hx'`, `exact hx'.2 hx.2`."
  have d : Disjoint (A ∩ B) (A ∩ Bᶜ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp at hx hx'
    exact hx'.2 hx.2
  hint "Combine `{d}` and `{e}` with additivity."
  hint (hidden := true) "Fold the right-hand side into one probability, then use `{e}`."
  hint (hidden := true) "Try `rw [← prob_union_of_disjoint _ _ {d}, ← {e}]`."
  rw [← prob_union_of_disjoint _ _ d, ← e]

/-!
# Conclusion

In `prob_union_of_disjoint _ _ d` the underscores stand for the two events. Lean reads them off
the type of `d`.

# On paper
Every outcome in $A$ is either in $B$ or not in $B$, so $A = (A \cap B) \cup (A \cap B^c)$. These two events are disjoint, since no outcome lies in both $B$ and $B^c$. By additivity,
$$\mathbb{P}[A] = \mathbb{P}[(A \cap B) \cup (A \cap B^c)] = \mathbb{P}[A \cap B] + \mathbb{P}[A \cap B^c].$$
-/
