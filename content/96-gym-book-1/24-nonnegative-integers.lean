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
id: gym-book-1.nonnegative-integers
title: "The nonnegative integers"
difficulty: 2
tags: sets integers casts
---

# Intro

Inside $\mathbb{R}$, the integers are `Set.range (fun n : ℤ ↦ (n : ℝ))` and the naturals `Set.range (fun n : ℕ ↦ (n : ℝ))`. `Set.Ici 0` is $[0, \infty)$.
-/

/-- $[0, \infty) \cap \mathbb{Z} = \mathbb{N}$. (Book, Exercise 2.2.4) -/
theorem book1_nonnegative_integers : Set.Ici (0 : ℝ) ∩ Set.range (fun n : ℤ ↦ (n : ℝ)) = Set.range (fun n : ℕ ↦ (n : ℝ)) := by
  hint (hidden := true) "A nonnegative integer is a natural number: `Int.eq_ofNat_of_zero_le` turns $0 ≤ n$ into $n = ↑m$ with $m : ℕ$."
  hint (hidden := true) "`exact_mod_cast` moves $0 ≤ (n : ℝ)$ down to $0 ≤ n$ in $\\mathbb{Z}$; `positivity` shows a natural number cast is $≥ 0$."
  hint (hidden := true) "Try `ext x`, then `constructor`."
  ext x
  constructor
  · rintro ⟨hx, n, rfl⟩
    have hx' : (0 : ℝ) ≤ n := hx
    have hn : (0 : ℤ) ≤ n := by exact_mod_cast hx'
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact ⟨m, by norm_cast⟩
  · rintro ⟨n, rfl⟩
    exact ⟨show (0 : ℝ) ≤ n by positivity, n, by norm_cast⟩

/-!
# On paper
($\subseteq$) Let $x \ge 0$ with $x = n$ for an integer $n$. Then $n \ge 0$, and a nonnegative integer is a natural number $m$; so $x = m \in \mathbb{N}$.

($\supseteq$) If $x = m$ for $m \in \mathbb{N}$, then $x \ge 0$, and $m$ is also an integer. So $x \in [0, \infty) \cap \mathbb{Z}$.
-/
