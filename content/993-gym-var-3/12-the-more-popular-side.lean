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
id: gym-var-3.the-more-popular-side
title: The more popular side
difficulty: 3
tags: double-counting inequalities
family: Counting in two ways
needs: counting series inequalities
goal_form: intro hpos hdeg
---
-/

/-- Let $R$ be a relation between finite sets $A$ and $B$ in which every $a \in A$ is related to some $b \in B$. Let $d(a)$ be the number of elements of $B$ related to $a$, and $e(b)$ the number of elements of $A$ related to $b$. If $d(a) \ge e(b)$ whenever $a \mathrel{R} b$, then $|A| \le |B|$. -/
theorem var3_the_more_popular_side {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    (∀ a, ∃ b, R a b) → (∀ a b, R a b → (Finset.univ.filter (fun a' => R a' b)).card
      ≤ (Finset.univ.filter (fun b' => R a b')).card) → Fintype.card α ≤ Fintype.card β := by
  hint (hidden := true) "Try `intro hpos hdeg`."
  intro hpos hdeg
  hint (hidden := true) "Library facts you may need: `Finset.sum_comm : ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y`, `Finset.sum_filter p f : ∑ a ∈ s with p a, f a = ∑ a ∈ s, if p a then f a else 0`, `Finset.card_pos : 0 < s.card ↔ s.Nonempty`, `nsmul_eq_mul : n • a = n * a`, `div_self_le_one a : a / a ≤ 1` and `one_div_le_one_div_of_le : 0 < a → a ≤ b → 1 / b ≤ 1 / a`."
  hint (hidden := true) "Counting the pairs themselves compares $\\sum d(a)$ with $\\sum e(b)$, which says nothing about $|A|$. Could the pairs carry weights, so that each $a$ contributes exactly $1$?"
  hint (hidden := true) "Give the pair $(a, b)$ the weight $1/d(a)$. Adding over all pairs gives $|A|$. Now compare with the weight $1/e(b)$."
  hint (hidden := true) "Work in ℚ. Show three facts: `∑ b, (if R a b then 1 / d a else 0) = 1` for each `a`, the same sum over `a` with `1 / e b` is `≤ 1` for each `b`, and the first weight is `≤` the second. Then `Finset.sum_le_sum` and `Finset.sum_comm`."
  hint (hidden := true) "Try `have hA : ∀ a, (∑ b, if R a b then (1 : ℚ) / (Finset.univ.filter (fun b' => R a b')).card else 0) = 1`."
  have hA : ∀ a, (∑ b, if R a b then
      (1 : ℚ) / (Finset.univ.filter (fun b' => R a b')).card else 0) = 1 := by
    intro a
    obtain ⟨b, hb⟩ := hpos a
    have h0 : 0 < (Finset.univ.filter (fun b' => R a b')).card :=
      Finset.card_pos.mpr ⟨b, by simp; exact hb⟩
    have h0' : (0 : ℚ) < (Finset.univ.filter (fun b' => R a b')).card := by exact_mod_cast h0
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hB : ∀ b, (∑ a, if R a b then
      (1 : ℚ) / (Finset.univ.filter (fun a' => R a' b)).card else 0) ≤ 1 := by
    intro b
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact div_self_le_one _
  have hle : ∀ a b, (if R a b then (1 : ℚ) / (Finset.univ.filter (fun b' => R a b')).card else 0)
      ≤ if R a b then (1 : ℚ) / (Finset.univ.filter (fun a' => R a' b)).card else 0 := by
    intro a b
    by_cases h : R a b
    · simp only [h, ite_true]
      have h0 : 0 < (Finset.univ.filter (fun a' => R a' b)).card :=
        Finset.card_pos.mpr ⟨a, by simp; exact h⟩
      have h0' : (0 : ℚ) < (Finset.univ.filter (fun a' => R a' b)).card := by exact_mod_cast h0
      have h1 : ((Finset.univ.filter (fun a' => R a' b)).card : ℚ)
        ≤ (Finset.univ.filter (fun b' => R a b')).card := by exact_mod_cast hdeg a b h
      exact one_div_le_one_div_of_le h0' h1
    · simp [h]
  have main : (Fintype.card α : ℚ) ≤ Fintype.card β := by
    calc (Fintype.card α : ℚ)
        = ∑ a, ∑ b, (if R a b then
            (1 : ℚ) / (Finset.univ.filter (fun b' => R a b')).card else 0) := by
          simp only [hA]; simp
      _ ≤ ∑ a, ∑ b, (if R a b then
            (1 : ℚ) / (Finset.univ.filter (fun a' => R a' b)).card else 0) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hle a b))
      _ = ∑ b, ∑ a, (if R a b then
            (1 : ℚ) / (Finset.univ.filter (fun a' => R a' b)).card else 0) :=
          Finset.sum_comm
      _ ≤ ∑ b : β, (1 : ℚ) := Finset.sum_le_sum (fun b _ => hB b)
      _ = Fintype.card β := by simp
  exact_mod_cast main

/-!
# Conclusion
Still one table and two orders of summation, but the degrees vary and are only compared along $R$. New is the weight: it turns "how many pairs" into "how many elements of $A$". Every row sum is $1$ by design.

# On paper
Give each pair $(a, b)$ with $a \mathrel{R} b$ the weight $1/d(a)$. By hypothesis $d(a) \ge 1$ for every $a$, and $e(b) \ge 1$ whenever some $a \mathrel{R} b$, so all fractions below make sense.

For a fixed $a$ there are $d(a)$ pairs $(a, b)$, each of weight $1/d(a)$, so their weights add up to $1$. Summing over $a$,
$$|A| = \sum_{a \mathrel{R} b} \frac{1}{d(a)} \le \sum_{a \mathrel{R} b} \frac{1}{e(b)},$$
since $d(a) \ge e(b) > 0$ for every pair in the sum.

Sort the last sum by $b$. If $e(b) \ge 1$, there are $e(b)$ pairs with second entry $b$, each contributing $1/e(b)$, for a total of $1$. If $e(b) = 0$, there are none, and the contribution is $0$. So each $b$ contributes at most $1$, the sum is at most $|B|$, and $|A| \le |B|$.
-/
