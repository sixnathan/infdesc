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
tags: double-counting equivalence-relations
needs: counting equivalence-relations
goal_form: intro hk
---

# Intro
The class of $a$ is the finite set of $b$ with $a \approx b$; the quotient $X/{\sim}$ is `Quotient s`, and `⟦a⟧` is the class of `a` in it.
-/

open Finset

/-- Let $|X| = n$ and let $\sim$ be an equivalence relation on $X$ whose classes all have size $k$. Then $n = |X/{\sim}| \cdot k$; so $k \mid n$, and $|X/{\sim}| = \frac{n}{k}$ if $k > 0$. (Book, Exercise 8.E.8) -/
theorem book3_equal_classes {X : Type} [Fintype X] [DecidableEq X] (s : Setoid X) [DecidableRel s.r] (k : ℕ) :
    (∀ a : X, (univ.filter (fun b => a ≈ b)).card = k) → Fintype.card X = Fintype.card (Quotient s) * k := by
  hint (hidden := true) "Try `intro hk`."
  intro hk
  hint (hidden := true) "`Finset.card_eq_sum_card_fiberwise H : s.card = ∑ b ∈ t, (s.filter (fun a => f a = b)).card` sums the sizes of the fibres of `f`, where `H : ∀ a ∈ s, f a ∈ t` (as a `Set.MapsTo`). And `Setoid.symm : a ≈ b → b ≈ a`."
  hint (hidden := true) "Sum the fibres of `x ↦ ⟦x⟧` over all classes. The fibre over `⟦a⟧` is the class of `a` (`Quotient.exact`, `Quotient.sound`), which has $k$ elements."
  hint (hidden := true) "Try `have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset X)) (t := (univ : Finset (Quotient s))) (f := fun x => (⟦x⟧ : Quotient s)) (fun x _ => Finset.mem_univ _)`."
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset X))
    (t := (univ : Finset (Quotient s))) (f := fun x => (⟦x⟧ : Quotient s)) (fun x _ => Finset.mem_univ _)
  have hfib : ∀ q ∈ (univ : Finset (Quotient s)),
      (univ.filter (fun x => (⟦x⟧ : Quotient s) = q)).card = k := by
    intro q _
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    rw [← hk a]
    have e : univ.filter (fun x => (⟦x⟧ : Quotient s) = ⟦a⟧) = univ.filter (fun b => a ≈ b) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact Setoid.symm (Quotient.exact h)
      · intro h
        exact Quotient.sound (Setoid.symm h)
    rw [e]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum

/-!
# On paper
The equivalence classes partition $X$, one class for each element of $X/{\sim}$, and each has $k$ elements. So by the addition
principle $n = \sum_{C \in X/\sim} |C| = |X/{\sim}| \cdot k$. Hence $k \mid n$, and if $k > 0$ then $|X/{\sim}| = n/k$.
-/
