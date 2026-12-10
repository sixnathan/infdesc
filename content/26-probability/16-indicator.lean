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
id: probability.indicator
title: Indicators
new_theorems: expect_const Finset.sum_boole Finset.filter_mem_eq_inter Finset.univ_inter
disabled_tactics: simp field_simp
---

# Intro

The **indicator** of an event $A$ is the random variable that is $1$ on outcomes in $A$ and $0$
elsewhere. Its expectation is exactly $\mathbb{P}[A]$, which links the two halves of this world.
Combined with linearity, this is the standard trick for computing expected counts: the expected
number of events among $A_1, \ldots, A_n$ that happen is $\sum_i \mathbb{P}[A_i]$.

You'll need three lemmas:

* `Finset.sum_boole : (∑ x ∈ s, if p x then 1 else 0) = ↑{x ∈ s | p x}.card` (a sum of ones
  counts);
* `Finset.filter_mem_eq_inter : {i ∈ s | i ∈ t} = s ∩ t`;
* `Finset.univ_inter : univ ∩ s = s`.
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

/-- $\mathbb{E}[\mathbf{1}_A] = \mathbb{P}[A]$. -/
theorem probability_indicator {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A : Finset Ω) :
    expect (fun ω => if ω ∈ A then 1 else 0) = prob A := by
  hint "Both sides are definitions."
  hint (hidden := true) "Unfold both: `unfold expect prob`."
  unfold expect prob
  hint "The numerator on the left is a sum of ones and zeros. What does it count?"
  hint (hidden := true) "Turn the sum into a count with `Finset.sum_boole`, then simplify the finset
  you get."
  hint (hidden := true) "Try `rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]`."
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-!
# Conclusion

So `expect_add` and `expect_indicator` together compute expected counts without listing a
single outcome.
-/
