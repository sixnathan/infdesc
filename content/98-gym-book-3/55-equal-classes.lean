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
id: gym-book-3.equal-classes
title: "Equivalence classes of equal size"
difficulty: 3
tags: combinatorics equivalence-relations
---

# Intro
The class of $a$ is the finite set of $b$ with $a \sim b$; the quotient $X/{\sim}$ is `Quotient s`.
-/

open Finset

/-- Let $|X| = n$ and let $\sim$ be an equivalence relation on $X$ whose classes all have size $k$. Then $k \mid n$ and $|X/{\sim}| = \frac{n}{k}$. (Book, Exercise 8.E.8) -/
theorem book3_equal_classes {X : Type} [Fintype X] [DecidableEq X] (s : Setoid X) [DecidableRel s.r]
    (k : ℕ) (hk : ∀ a : X, (univ.filter (fun b => s.r a b)).card = k) :
    k ∣ Fintype.card X ∧ Fintype.card (Quotient s) = Fintype.card X / k := by
  hint (hidden := true) "The classes partition $X$, one class per element of $X/{\\sim}$, each of size $k$. So $n = |X/{\\sim}| \\cdot k$."
  hint (hidden := true) "`Finset.card_eq_sum_card_fiberwise` with `f := Quotient.mk s` sums the fibre sizes; the fibre over `⟦a⟧` is the class of `a` (`Quotient.exact`, `Quotient.sound`). If `k = 0`, use `Fintype.card_quotient_le`."
  hint (hidden := true) "Try `have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset X)) (t := (univ : Finset (Quotient s))) (f := fun x => (Quotient.mk s x)) (fun x _ => Finset.mem_univ _)`."
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset X))
    (t := (univ : Finset (Quotient s))) (f := fun x => (Quotient.mk s x)) (fun x _ => Finset.mem_univ _)
  have hfib : ∀ q ∈ (univ : Finset (Quotient s)),
      (univ.filter (fun x => Quotient.mk s x = q)).card = k := by
    intro q _
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    rw [← hk a]
    have e : univ.filter (fun x => Quotient.mk s x = Quotient.mk s a) = univ.filter (fun b => s.r a b) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact s.iseqv.symm (Quotient.exact h)
      · intro h
        exact Quotient.sound (s.iseqv.symm h)
    rw [e]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ] at hsum
  rw [Finset.card_univ] at hsum
  refine ⟨⟨Fintype.card (Quotient s), by rw [hsum, mul_comm]⟩, ?_⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0, mul_zero] at hsum
    rw [h0, Nat.div_zero]
    have := Fintype.card_quotient_le s
    omega
  · rw [hsum, Nat.mul_div_cancel _ hpos]

/-!
# On paper
The equivalence classes partition $X$, and they are in bijection with $X/{\sim}$. Each has $k$ elements, so by the addition
principle $n = \sum_{C \in X/\sim} |C| = |X/{\sim}| \cdot k$. Hence $k \mid n$, and if $k > 0$ then $|X/{\sim}| = n/k$. If $k = 0$, then
every class is empty, but $a \in [a]$, so $X = \varnothing$, $X/{\sim} = \varnothing$, and $|X/{\sim}| = 0 = n/k$ with the convention $n/0 = 0$.
-/
