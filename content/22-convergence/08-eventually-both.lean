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
id: convergence.eventually-both
title: Eventually, both
new_theorems: le_max_left le_max_right max_le_iff
goal_form: intro h1 h2
---

# Intro

A fact true from $N_1$ on and another true from $N_2$ on both hold from $\max(N_1, N_2)$ on.

`max_le_iff` splits `max a b ≤ m` into `a ≤ m ∧ b ≤ m`; `ge_iff_le` turns `m ≥ k` into `k ≤ m`.
`le_max_left` and `le_max_right` give `a ≤ max a b` and `b ≤ max a b`.

Type `\1` for ₁.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $P(n)$ holds for $n \ge N_1$ and $Q(n)$ for $n \ge N_2$, then eventually both hold. -/
theorem convergence_eventually_both (P Q : ℕ → Prop) (N₁ N₂ : ℕ) :
    (∀ n ≥ N₁, P n) → (∀ n ≥ N₂, Q n) → ∃ N, ∀ n ≥ N, P n ∧ Q n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint "Which `N` is late enough for both `{h1}` and `{h2}`?"
  hint (hidden := true) "The larger one. Try `use max N₁ N₂`."
  use max N₁ N₂
  hint (hidden := true) "Try `intro n hn`."
  intro n hn
  hint "`{hn}` is about `max N₁ N₂`; you need `N₁` and `N₂` separately."
  hint (hidden := true) "Try `rw [ge_iff_le, max_le_iff] at {hn}`."
  rw [ge_iff_le, max_le_iff] at hn
  hint "Each half of the goal comes from `{h1}` or `{h2}`."
  hint (hidden := true) "Try `exact ⟨{h1} n {hn}.1, {h2} n {hn}.2⟩`."
  exact ⟨h1 n hn.1, h2 n hn.2⟩

/-!
# On paper
Let $N = \max(N_1, N_2)$ and let $n \ge N$. Then $n \ge N \ge N_1$, so $P(n)$ holds, and $n \ge N \ge N_2$, so $Q(n)$ holds. Hence $P(n)$ and $Q(n)$ both hold for all $n \ge N$.
-/
