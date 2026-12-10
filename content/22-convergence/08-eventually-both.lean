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
---

# Intro

Many proofs combine two facts, each true *eventually*: one from index $N_1$ on, the other from
$N_2$ on. Both hold from $\max(N_1, N_2)$ on.

* `le_max_left a b : a ≤ max a b` and `le_max_right a b : b ≤ max a b`
* `max_le_iff : max a b ≤ c ↔ a ≤ c ∧ b ≤ c`

A hypothesis `hn : n ≥ max N₁ N₂` is really `max N₁ N₂ ≤ n`; `rw [ge_iff_le, max_le_iff] at hn`
splits it into `N₁ ≤ n ∧ N₂ ≤ n`. (Type `₁` as `\1`.)
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $P(n)$ holds for all $n \ge N_1$ and $Q(n)$ for all $n \ge N_2$, then eventually both
hold. -/
theorem convergence_eventually_both (P Q : ℕ → Prop) (N₁ N₂ : ℕ) (h1 : ∀ n ≥ N₁, P n)
    (h2 : ∀ n ≥ N₂, Q n) : ∃ N, ∀ n ≥ N, P n ∧ Q n := by
  hint "Which threshold `N` is late enough for both `{h1}` and `{h2}`?"
  hint (hidden := true) "The larger of the two: `use max N₁ N₂`."
  use max N₁ N₂
  hint (hidden := true) "`intro n hn`"
  intro n hn
  hint "`{hn}` is about `max N₁ N₂`; you need facts about `N₁` and `N₂` separately."
  hint (hidden := true) "Split `{hn}`: `rw [ge_iff_le, max_le_iff] at {hn}`."
  rw [ge_iff_le, max_le_iff] at hn
  hint "Each half of the goal comes from one of `{h1}`, `{h2}`."
  hint (hidden := true) "`exact ⟨{h1} n {hn}.1, {h2} n {hn}.2⟩`"
  exact ⟨h1 n hn.1, h2 n hn.2⟩

/-!
# Conclusion

You will use this pattern in each of the remaining levels.
-/
