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
id: convergence.sum
title: The sum of limits
goal_form: intro ha hb
---

# Intro

**Limit law for sums.** If $a_n \to L$ and $b_n \to M$ then $a_n + b_n \to L + M$.

> The triangle inequality `abs_add_le a b : |a + b| ≤ |a| + |b|` comes from the Inequalities world.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $a_n \to L$ and $b_n \to M$, then $a_n + b_n \to L + M$. -/
theorem convergence_sum (a b : ℕ → ℝ) (L M : ℝ) :
    ConvergesTo a L → ConvergesTo b M → ConvergesTo (fun n => a n + b n) (L + M) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro ha hb`."
  intro ha hb
  hint "The error is made of two errors. How small must each be?"
  hint (hidden := true) "Half the tolerance each: apply `{ha}` and `{hb}` with `ε / 2`."
  hint (hidden := true) "Try `intro ε hε`, then `obtain ⟨N₁, h1⟩ := {ha} (ε / 2) (by linarith)`, and likewise for `{hb}`."
  intro ε hε
  obtain ⟨N₁, h1⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N₂, h2⟩ := hb (ε / 2) (by linarith)
  hint "Choose `N` so both bounds apply, as in *Eventually, both*."
  hint (hidden := true) "Try `use max N₁ N₂`, `intro n hn`, `rw [ge_iff_le, max_le_iff] at hn`."
  use max N₁ N₂
  intro n hn
  rw [ge_iff_le, max_le_iff] at hn
  hint (hidden := true) "Try `have h1n := h1 n hn.1` and `have h2n := h2 n hn.2`."
  have h1n := h1 n hn.1
  have h2n := h2 n hn.2
  hint "Rewrite inside the bars so that `a n - L` and `b n - M` appear."
  hint (hidden := true) "Try `have key : a n + b n - (L + M) = (a n - L) + (b n - M) := by ring`, then `rw [key]`."
  have key : a n + b n - (L + M) = (a n - L) + (b n - M) := by ring
  rw [key]
  hint "How does the size of a sum compare with its parts?"
  hint (hidden := true) "Try `have tri := abs_add_le (a n - L) (b n - M)`."
  have tri := abs_add_le (a n - L) (b n - M)
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

The same proof shows $a_n - b_n \to L - M$: only `key` changes.

# On paper
Let $\varepsilon > 0$. Since $a_n \to L$ there is $N_1$ with $|a_n - L| < \frac\varepsilon2$ for all $n \ge N_1$; likewise there is $N_2$ with $|b_n - M| < \frac\varepsilon2$ for all $n \ge N_2$. Let $N = \max(N_1, N_2)$ and $n \ge N$. By the triangle inequality,
$$|(a_n + b_n) - (L + M)| = |(a_n - L) + (b_n - M)| \le |a_n - L| + |b_n - M| < \tfrac\varepsilon2 + \tfrac\varepsilon2 = \varepsilon.$$
Hence $a_n + b_n \to L + M$.
-/
