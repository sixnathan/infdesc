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
id: series.constant-factor
title: Pulling out a constant
new_theorems: Finset.sum_mul
---

# Intro

A constant factor comes out of a finite sum: distributivity, `n` times over.

`Finset.sum_mul` states `(∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c`. A rewrite with `←` goes the other way.

Type `\l` for ←.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- $\sum_{k<n} a_k\,c = \bigl(\sum_{k<n} a_k\bigr)c$. -/
theorem series_constant_factor (a : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    partialSum (fun k => a k * c) n = partialSum a n * c := by
  hint "Make the sums visible first."
  hint (hidden := true) "Try `unfold partialSum`."
  unfold partialSum
  hint "The sides differ in where `c` sits. Which way does `Finset.sum_mul` go?"
  hint (hidden := true) "Try `rw [Finset.sum_mul]`."
  rw [Finset.sum_mul]

/-!
# On paper
By the distributive law, $(a_0 + a_1 + \cdots + a_{n-1})c = a_0 c + a_1 c + \cdots + a_{n-1} c$. Formally, by induction on $n$: both sides are $0$ when $n = 0$, and if the identity holds for $n$, then $s_{n+1}c = (a_n + s_n)c = a_n c + s_n c$, which is $a_n c$ plus the sum of the first $n$ terms $a_k c$.
-/
