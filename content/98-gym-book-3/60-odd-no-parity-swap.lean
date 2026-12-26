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
id: gym-book-3.odd-no-parity-swap
title: "No parity-swapping involution on an odd set"
difficulty: 2
tags: involutions parity
needs: counting
goal_form: intro hodd par h hinv
---

# Intro
A partition into "even" and "odd" parts is encoded by a function `par : X → Bool`; $h$ swaps parity if `par (h x) ≠ par x` for every $x$.
-/

open Finset

/-- If $X$ is finite and $|X|$ is odd, then there is no parity-swapping involution $X \to X$. (Book, Exercise 8.E.17) -/
theorem book3_odd_no_parity_swap {X : Type} [Fintype X] :
    Fintype.card X % 2 = 1 → ∀ (par : X → Bool), ∀ (h : X → X), (∀ x, h (h x) = x) → (¬ ∀ x, par (h x) ≠ par x) := by
  hint (hidden := true) "Try `intro hodd par h hinv`."
  intro hodd par h hinv
  hint (hidden := true) "`Finset.card_nbij' i j hi hj hl hr : s.card = t.card` when `i` maps `s` into `t` (`hi`), `j` maps `t` into `s` (`hj`), and `∀ a ∈ s, j (i a) = a` (`hl`) and `∀ b ∈ t, i (j b) = b` (`hr`)."
  hint (hidden := true) "A parity-swapping involution restricts to a bijection from $X^+$ to $X^-$ (`Finset.card_nbij' h h`), so $|X^+| = |X^-|$; with `Finset.card_filter_add_card_filter_not`, $|X| = 2|X^+|$ is even."
  hint (hidden := true) "Try `intro hswap`."
  intro hswap
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset X)) (fun x => par x = true)
  have heq : (univ.filter (fun x => par x = true)).card
      = (univ.filter (fun x => ¬ par x = true)).card := by
    apply Finset.card_nbij' h h
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      have := hswap x
      rw [hx] at this
      simp only [ne_eq, Bool.not_eq_true] at this ⊢
      exact this
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      have := hswap x
      simp only [ne_eq, Bool.not_eq_true] at hx this ⊢
      rw [hx] at this
      simp only [Bool.not_eq_false] at this
      exact this
    · intro x _
      exact hinv x
    · intro x _
      exact hinv x
  rw [Finset.card_univ] at hsplit
  omega

/-!
# On paper
Suppose $h$ is a parity-swapping involution. It maps $X^+$ into $X^-$ and $X^-$ into $X^+$, and $h \circ h = \mathrm{id}$, so its
restriction $X^+ \to X^-$ is a bijection with inverse the restriction $X^- \to X^+$. Hence $|X^+| = |X^-|$, and since $X^+, X^-$
partition $X$, $|X| = 2|X^+|$ is even, contradicting that $|X|$ is odd.
-/
