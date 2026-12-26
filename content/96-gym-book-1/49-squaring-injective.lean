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
id: gym-book-1.squaring-injective
title: "Is squaring injective?"
difficulty: 2
tags: injective
needs: finite-sets
---

# Intro

$g(n) = n^2$ as a map $\mathbb{Z} \to \mathbb{N}$ is written with `Int.toNat`, which turns a nonnegative integer into a natural number.
-/

/-- $f : \mathbb{N} \to \mathbb{Z}$, $f(n) = n^2$ is injective, and $g : \mathbb{Z} \to \mathbb{N}$, $g(n) = n^2$ is not. (Book, Exercise 3.2.7) -/
theorem book1_squaring_injective : Function.Injective (fun n : ℕ ↦ (n : ℤ) ^ 2) ∧ ¬ Function.Injective (fun n : ℤ ↦ (n ^ 2).toNat) := by
  hint (hidden := true) "For $f$: if $m^2 = n^2$ with $m, n ≥ 0$ then $m = n$. For $g$: $g(1) = g(-1)$."
  hint (hidden := true) "Move $f$'s equation to `ℕ` with `exact_mod_cast`, then use `Nat.pow_left_injective`. For $g$, `norm_num` refutes $1 = -1$."
  hint (hidden := true) "Try `constructor`, then `intro m n h`."
  constructor
  · intro m n h
    have h0 : (m : ℤ) ^ 2 = (n : ℤ) ^ 2 := h
    have h' : m ^ 2 = n ^ 2 := by exact_mod_cast h0
    exact Nat.pow_left_injective (by norm_num) h'
  · intro h
    have h1 := @h 1 (-1) (by norm_num)
    norm_num at h1

/-!
# On paper
$f$ is injective: if $m, n \in \mathbb{N}$ and $m^2 = n^2$, then $(m - n)(m + n) = 0$. If $m + n = 0$ then $m = n = 0$; otherwise $m - n = 0$. Either way $m = n$.

$g$ is not injective: $g(1) = 1 = g(-1)$ but $1 \ne -1$. The difference is the domain: negative inputs are what break injectivity.
-/
