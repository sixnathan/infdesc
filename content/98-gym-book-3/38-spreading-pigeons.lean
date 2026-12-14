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
tags: combinatorics pigeonhole
---

# Intro
$X = [m]$ and $Y = [n]$ are `Fin m` and `Fin n`; $f^{-1}[\{a\}]$ is the set of $x$ with $f(x) = a$.
-/

open Finset

/-- Let $q \in \mathbb{N}$ and $|X| = m$, $|Y| = n$. If $m \leq qn$, then there is $f : X \to Y$ with $|f^{-1}[\{a\}]| \leq q$ for all $a \in Y$. (Book, Exercise 8.1.33) -/
theorem book3_spreading_pigeons (m n q : ℕ) (h : m ≤ q * n) :
    ∃ f : Fin m → Fin n, ∀ a : Fin n, (univ.filter (fun x => f x = a)).card ≤ q := by
  hint (hidden := true) "Send $x$ to $\\lfloor x / q \\rfloor$: it is $< n$ because $x < m \\leq qn$. The fibre of $a$ is inside $\\{aq, \\dots, aq + q - 1\\}$."
  hint (hidden := true) "For the bound, map the fibre injectively into `range q` by `x ↦ x % q` (`Finset.card_le_card_of_injOn`): two elements with the same quotient and remainder are equal by `Nat.div_add_mod`."
  hint (hidden := true) "Try `refine ⟨fun x => ⟨x.val / q, Nat.div_lt_of_lt_mul (by have := x.2; omega)⟩, fun a => ?_⟩`."
  refine ⟨fun x => ⟨x.val / q, Nat.div_lt_of_lt_mul (by have := x.2; omega)⟩, fun a => ?_⟩
  calc _ ≤ (range q).card := Finset.card_le_card_of_injOn (fun x : Fin m => x.val % q) ?_ ?_
    _ = q := Finset.card_range q
  · intro x _
    simp only [Finset.coe_range, Set.mem_Iio]
    apply Nat.mod_lt
    have := x.2
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    rw [h0] at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    have hx' := congrArg Fin.val hx
    have hy' := congrArg Fin.val hy
    simp only at hx' hy' hxy
    have e1 := Nat.div_add_mod x.val q
    have e2 := Nat.div_add_mod y.val q
    apply Fin.ext
    rw [← e1, ← e2, hx', hy', hxy]

/-!
# On paper
Number $X = \{0, \dots, m-1\}$ and $Y = \{0, \dots, n-1\}$. If $q = 0$ then $m = 0$ and the empty function works. Otherwise
let $f(x) = \lfloor x/q \rfloor$; since $x < m \leq qn$, $f(x) < n$. If $f(x) = a$ then $x = aq + r$ with $0 \leq r < q$, and $x$
is determined by $r$. So $x \mapsto x \bmod q$ is an injection from $f^{-1}[\{a\}]$ into $\{0, \dots, q-1\}$, and
$|f^{-1}[\{a\}]| \leq q$.
-/
