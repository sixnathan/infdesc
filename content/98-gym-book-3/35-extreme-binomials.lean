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
id: gym-book-3.extreme-binomials
title: "The binomial coefficients at the edges"
difficulty: 1
tags: combinatorics binomial
disabled_tactics: simp norm_num
needs: counting
---

# Intro
As in the book, $\binom{n}{k}$ counts the $k$-element subsets of an $n$-element set, here `range n` $= \{0, \dots, n-1\}$.
-/

open Finset

/-- For $n \in \mathbb{N}$: $\binom{n}{0} = 1$, $\binom{n}{1} = n$ and $\binom{n}{n} = 1$. (Book, Exercise 8.1.6) -/
theorem book3_extreme_binomials (n : ℕ) :
    (powersetCard 0 (range n)).card = 1 ∧ (powersetCard 1 (range n)).card = n ∧
      (powersetCard n (range n)).card = 1 := by
  hint (hidden := true) "There is one empty subset, $n$ singletons, and one subset with all $n$ elements."
  hint (hidden := true) "`Finset.card_powersetCard` turns each count into a binomial coefficient; then `Nat.choose_zero_right`, `Nat.choose_one_right`, `Nat.choose_self`."
  hint (hidden := true) "Try `rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_range]`."
  rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_range]
  exact ⟨Nat.choose_zero_right n, Nat.choose_one_right n, Nat.choose_self n⟩

/-!
# On paper
The only $0$-element subset of $[n]$ is $\varnothing$, so $\binom{n}{0} = 1$. The $1$-element subsets are the singletons
$\{a\}$, $a \in [n]$, and $a \mapsto \{a\}$ is a bijection, so $\binom{n}{1} = n$. An $n$-element subset of the
$n$-element set $[n]$ must be $[n]$ itself, so $\binom{n}{n} = 1$.
-/
