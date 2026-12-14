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
id: probability.constant
title: A constant random variable
new_theorems: expect_add nsmul_eq_mul mul_div_cancel_left₀
disabled_tactics: simp field_simp
---

# Intro

A random variable that always takes the value $c$ has expectation $c$. The sum is
$|\Omega| \cdot c$, and dividing by $|\Omega|$ gives $c$ back. Three lemmas do it:

```
Finset.sum_const : ∑ _x ∈ s, c = s.card • c
nsmul_eq_mul : n • a = n * a
mul_div_cancel_left₀ (b) : a ≠ 0 → a * b / a = b
```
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

/-- $\mathbb{E}[c] = c$. -/
theorem probability_constant {Ω : Type} [Fintype Ω] [Nonempty Ω] (c : ℚ) : expect (fun _ : Ω => c) = c := by
  hint "Look inside `expect`."
  hint (hidden := true) "Try `unfold expect`."
  unfold expect
  hint "What is the sum of `c` over all outcomes?"
  hint (hidden := true) "Compute the sum, turn `•` into `*`, then cancel."
  hint (hidden := true) "Try `rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]`."
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  hint "The side condition: `|Ω| ≠ 0`."
  hint (hidden := true) "Try `exact_mod_cast Fintype.card_ne_zero`."
  exact_mod_cast Fintype.card_ne_zero

/-!
# Conclusion

With linearity this gives $\mathbb{E}[X + c] = \mathbb{E}[X] + c$.

# On paper
Let $X$ be the random variable with $X(\omega) = c$ for every $\omega$. The sum $\sum_{\omega \in \Omega} c$ has $|\Omega|$ terms, each equal to $c$, so it equals $|\Omega| \cdot c$. Since $\Omega$ is nonempty, $|\Omega| \ne 0$, and
$$\mathbb{E}[X] = \frac{|\Omega| \cdot c}{|\Omega|} = c.$$
-/
