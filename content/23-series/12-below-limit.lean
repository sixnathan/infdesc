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
id: series.below-limit
title: Below the limit
new_theorems: not_le
---

# Intro

For a series with non-negative terms, the partial sums increase. If they converge, the limit is
an upper bound for all of them. Let us prove that for any increasing sequence.

**Informal proof.** Suppose $s_n > L$ for some $n$. Take $ε = s_n - L > 0$. For $m \ge N$ we
have $s_m < L + ε = s_n$. But for $m = \max(N, n)$ we also have $s_m \ge s_n$, since $m \ge n$
and the sequence is increasing. Contradiction.

* `not_le : ¬ a ≤ b ↔ b < a` turns the negated goal from `by_contra` into a strict inequality.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- If $(s_n)$ is increasing and $s_n \to L$, then $s_n \le L$ for every $n$. -/
theorem series_below_limit (s : ℕ → ℝ) (L : ℝ) (hmono : ∀ m n, m ≤ n → s m ≤ s n)
    (h : ConvergesTo s L) (n : ℕ) : s n ≤ L := by
  hint "Suppose not: `by_contra hlt`, then `have hlt' : L < s n := not_le.mp {hlt}`."
  by_contra hlt
  have hlt' : L < s n := not_le.mp hlt
  hint "Use the tolerance `ε = s n - L`: `obtain ⟨N, hN⟩ := {h} (s n - L) (by linarith)`."
  obtain ⟨N, hN⟩ := h (s n - L) (by linarith)
  hint "Look at the index `max N n`: you get both `|s (max N n) - L| < s n - L` (from `{hN}`) and
  `s n ≤ s (max N n)` (from `{hmono}`)."
  hint (hidden := true) "`have h1 := {hN} (max N n) (le_max_left N n)` and
  `have h2 := {hmono} n (max N n) (le_max_right N n)`."
  have h1 := hN (max N n) (le_max_left N n)
  have h2 := hmono n (max N n) (le_max_right N n)
  hint (hidden := true) "`rw [abs_lt] at h1`, then `linarith`."
  rw [abs_lt] at h1
  linarith

/-!
# Conclusion

In the boss level this fact is available as `le_limit_of_monotone`.
-/
