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
id: probability.neither
title: "Neither happens"
new_theorems: expect_indicator
disabled_tactics: field_simp
goal_form: intro h
---

# Intro

Two independent machines fail with probabilities $p$ and $q$. Then neither fails with
probability $(1-p)(1-q)$:
$$\mathbb{P}[A^c \cap B^c] = (1 - \mathbb{P}[A])(1 - \mathbb{P}[B]).$$
Everything you need is in your inventory.
-/

/-- The uniform probability of an event `A` in a finite sample space `Ω`: the fraction of
outcomes that lie in `A`. -/
def prob {Ω : Type} [Fintype Ω] (A : Finset Ω) : ℚ := A.card / Fintype.card Ω

/-- The conditional probability of `A` given `B`. -/
def condProb {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) : ℚ := prob (A ∩ B) / prob B

/-- Events `A` and `B` are independent. -/
def Indep {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) : Prop :=
  prob (A ∩ B) = prob A * prob B

/-- The expectation of a random variable `X` on a uniform finite sample space. -/
def expect {Ω : Type} [Fintype Ω] (X : Ω → ℚ) : ℚ := (∑ ω, X ω) / Fintype.card Ω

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

/-- Proved in an earlier level. -/
lemma Indep.compl_right {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {A B : Finset Ω} (h : Indep A B) :
    Indep A Bᶜ := by
  unfold Indep at h ⊢
  have t := prob_split A B
  rw [h] at t
  rw [prob_compl]
  linarith

/-- Proved in an earlier level. -/
lemma expect_add {Ω : Type} [Fintype Ω] (X Y : Ω → ℚ) :
    expect (fun ω => X ω + Y ω) = expect X + expect Y := by
  unfold expect
  rw [Finset.sum_add_distrib, add_div]

/-- Proved in an earlier level. -/
lemma expect_const {Ω : Type} [Fintype Ω] [Nonempty Ω] (c : ℚ) : expect (fun _ : Ω => c) = c := by
  unfold expect
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

/-- Proved in an earlier level. -/
lemma expect_indicator {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A : Finset Ω) :
    expect (fun ω => if ω ∈ A then 1 else 0) = prob A := by
  unfold expect prob
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- If $A$ and $B$ are independent, then $\mathbb{P}[A^c \cap B^c] = (1 - \mathbb{P}[A])(1 - \mathbb{P}[B])$. -/
theorem probability_neither {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {A B : Finset Ω} :
    Indep A B → prob (Aᶜ ∩ Bᶜ) = (1 - prob A) * (1 - prob B) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "One piece of `Bᶜ` is `Aᶜ ∩ Bᶜ`. What do you know about the other?"
  hint (hidden := true) "`A` and `Bᶜ` are independent, by an earlier level."
  hint (hidden := true) "Try `have h1 := Indep.compl_right {h}`."
  have h1 := Indep.compl_right h
  hint "Make `{h1}` an equation of probabilities."
  hint (hidden := true) "Try `unfold Indep at {h1}`."
  unfold Indep at h1
  hint "Split `Bᶜ` along `A`."
  hint (hidden := true) "Try `have t := prob_split Bᶜ A`."
  have t := prob_split Bᶜ A
  hint "Flip the pieces of `t` to match `{h1}` and the goal."
  hint (hidden := true) "Use `Finset.inter_comm` twice, then `{h1}` and `prob_compl`."
  hint (hidden := true) "Try `rw [Finset.inter_comm Bᶜ A, Finset.inter_comm Bᶜ Aᶜ, {h1}, prob_compl] at t`."
  rw [Finset.inter_comm Bᶜ A, Finset.inter_comm Bᶜ Aᶜ, h1, prob_compl] at t
  hint "`t` now pins down `prob (Aᶜ ∩ Bᶜ)`."
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

Mathlib's `MeasureTheory` proves all of this for general measures, from the same ideas.

# On paper
Suppose $A$ and $B$ are independent. Then $A$ and $B^c$ are independent, so $\mathbb{P}[A \cap B^c] = \mathbb{P}[A]\,\mathbb{P}[B^c] = \mathbb{P}[A](1 - \mathbb{P}[B])$. Splitting $B^c$ along $A$,
$$\mathbb{P}[B^c] = \mathbb{P}[A \cap B^c] + \mathbb{P}[A^c \cap B^c].$$
By the complement rule $\mathbb{P}[B^c] = 1 - \mathbb{P}[B]$, so
$$\mathbb{P}[A^c \cap B^c] = (1 - \mathbb{P}[B]) - \mathbb{P}[A](1 - \mathbb{P}[B]) = (1 - \mathbb{P}[A])(1 - \mathbb{P}[B]).$$
-/
