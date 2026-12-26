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
id: gym-book-3.spreading-pigeons
title: "Pigeons spread out evenly"
difficulty: 3
tags: pigeonhole
needs: counting division
goal_form: intro h
---

# Intro
$X = [m]$ and $Y = [n]$ are `range m` and `range n`. A function $X \to Y$ is a function `f : ℕ → ℕ` that maps `range m` into `range n`, and $f^{-1}[\{a\}]$ is the set of $x \in X$ with $f(x) = a$.
-/

open Finset

/-- Let $q \in \mathbb{N}$ and $|X| = m$, $|Y| = n$. If $m \leq qn$, then there is $f : X \to Y$ with $|f^{-1}[\{a\}]| \leq q$ for all $a \in Y$. (Book, Exercise 8.1.33) -/
theorem book3_spreading_pigeons (m n q : ℕ) :
    m ≤ q * n → ∃ f : ℕ → ℕ, (∀ x ∈ range m, f x ∈ range n) ∧
      ∀ a ∈ range n, ((range m).filter (fun x => f x = a)).card ≤ q := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Send $x$ to $x / q$. It is $< n$ because $x < m \\leq qn$: use `Nat.div_add_mod` and `gcongr`."
  hint (hidden := true) "For the bound, argue by contradiction: if a fibre had more than $q$ elements, two of them would have the same remainder mod $q$ (pigeonhole into `range q`), and also the same quotient, so they would be equal."
  hint (hidden := true) "Try `refine ⟨fun x => x / q, ?_, ?_⟩`."
  refine ⟨fun x => x / q, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    have h2 := Nat.div_add_mod x q
    by_contra h3
    push Not at h3
    have h4 : q * n ≤ q * (x / q) := by gcongr
    omega
  · intro a ha
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, y, hy, hxy, hr⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (range m).filter (fun x => x / q = a)) (t := range q)
      (f := fun x => x % q) (by rw [Finset.card_range]; exact hc) (by
        intro x hx
        simp at hx ⊢
        rcases Nat.eq_zero_or_pos q with h0 | hq
        · rw [h0] at h
          omega
        · exact Nat.mod_lt _ hq)
    simp at hx hy hr
    have e1 := Nat.div_add_mod x q
    have e2 := Nat.div_add_mod y q
    rw [hx.2, hr] at e1
    rw [hy.2] at e2
    omega

/-!
# On paper
Number $X = \{0, \dots, m-1\}$ and $Y = \{0, \dots, n-1\}$, and let $f(x) = \lfloor x/q \rfloor$. If $f(x) \geq n$ then
$x \geq q f(x) \geq qn \geq m$, which is impossible; so $f$ maps $X$ into $Y$. Suppose some fibre $f^{-1}[\{a\}]$ had more than $q$
elements. Their remainders mod $q$ lie in $\{0, \dots, q-1\}$, so by the pigeonhole principle two different elements $x \neq y$ of
the fibre have the same remainder. They also have the same quotient $a$, so $x = aq + r = y$, a contradiction. Hence
$|f^{-1}[\{a\}]| \leq q$.
-/
