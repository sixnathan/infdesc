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
id: probability.independence
title: Independence
new_theorems: bayes
new_definitions: Indep
disabled_tactics: field_simp
goal_form: intro h
---

# Intro

**Definition.** Events $A$ and $B$ are *independent* when knowing one tells you nothing about
the other:
$$\mathbb{P}[A \cap B] = \mathbb{P}[A]\,\mathbb{P}[B].$$
Here this is `Indep A B`. If $A$ is independent of $B$, it should also be independent of
“not $B$”.

Type `\|-` for ⊢.
-/

/-- The uniform probability of an event `A` in a finite sample space `Ω`: the fraction of
outcomes that lie in `A`. -/
def prob {Ω : Type} [Fintype Ω] (A : Finset Ω) : ℚ := A.card / Fintype.card Ω

/-- The conditional probability of `A` given `B`. -/
def condProb {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) : ℚ := prob (A ∩ B) / prob B

/-- Events `A` and `B` are independent. -/
def Indep {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) : Prop :=
  prob (A ∩ B) = prob A * prob B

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

/-- Proved in an earlier level. -/
lemma prob_union {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) :
    prob (A ∪ B) = prob A + prob B - prob (A ∩ B) := by
  have e : A ∪ B = A ∪ (B ∩ Aᶜ) := by
    ext x
    simp
    tauto
  have d : Disjoint A (B ∩ Aᶜ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp at hx'
    exact hx'.2 hx
  rw [e, prob_union_of_disjoint _ _ d, prob_split B A, Finset.inter_comm B A]
  ring

/-- Proved in an earlier level. -/
lemma prob_union_le {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) :
    prob (A ∪ B) ≤ prob A + prob B := by
  rw [prob_union]
  have h := prob_nonneg (A ∩ B)
  linarith

/-- Proved in an earlier level. -/
lemma condProb_mul {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) (h : prob B ≠ 0) :
    condProb A B * prob B = prob (A ∩ B) := by
  unfold condProb
  rw [div_mul_cancel₀ _ h]

/-- Proved in an earlier level. -/
lemma bayes {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) (hA : prob A ≠ 0) :
    condProb A B = condProb B A * prob A / prob B := by
  unfold condProb
  rw [div_mul_cancel₀ _ hA, Finset.inter_comm]

/-- If $A$ and $B$ are independent, so are $A$ and $B^c$. -/
theorem probability_independence {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {A B : Finset Ω} :
    Indep A B → Indep A Bᶜ := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "`Indep` is a definition, in the hypothesis and in the goal."
  hint (hidden := true) "Try `unfold Indep at {h} ⊢`."
  unfold Indep at h ⊢
  hint "Which earlier level relates `prob (A ∩ Bᶜ)`, `prob A` and `prob (A ∩ B)`?"
  hint (hidden := true) "Split `A` along `B`, then rewrite with `{h}`."
  hint (hidden := true) "Try `have t := prob_split A B`, then `rw [{h}] at t`."
  have t := prob_split A B
  rw [h] at t
  hint "The goal mentions `prob Bᶜ`. Get rid of it."
  hint (hidden := true) "Use the complement rule. `linarith` treats products as atoms."
  hint (hidden := true) "Try `rw [prob_compl]`, then `linarith`."
  rw [prob_compl]
  linarith

/-!
# Conclusion

By symmetry the same holds for $A^c$ and $B$, and then for $A^c$ and $B^c$.

# On paper
Suppose $A$ and $B$ are independent, so $\mathbb{P}[A \cap B] = \mathbb{P}[A]\,\mathbb{P}[B]$. Splitting $A$ along $B$,
$$\mathbb{P}[A] = \mathbb{P}[A \cap B] + \mathbb{P}[A \cap B^c] = \mathbb{P}[A]\,\mathbb{P}[B] + \mathbb{P}[A \cap B^c].$$
Hence, using the complement rule,
$$\mathbb{P}[A \cap B^c] = \mathbb{P}[A](1 - \mathbb{P}[B]) = \mathbb{P}[A]\,\mathbb{P}[B^c],$$
so $A$ and $B^c$ are independent.
-/
