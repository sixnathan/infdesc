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
goal_form: intro hmono h n
---

# Intro

If an increasing sequence converges, its limit bounds every term.

```
have hlt' := not_le.mp hlt
```

turns `hlt : ¬ a ≤ b` into `hlt' : b < a`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- If $(s_n)$ is increasing and $s_n \to L$, then $s_n \le L$ for every $n$. -/
theorem series_below_limit (s : ℕ → ℝ) (L : ℝ) :
    (∀ m n, m ≤ n → s m ≤ s n) → ConvergesTo s L → ∀ n : ℕ, s n ≤ L := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hmono h n`."
  intro hmono h n
  hint "If `s n` exceeded `L`, why couldn't later terms approach `L`?"
  hint (hidden := true) "Argue by contradiction; turn the negation into `L < s n`."
  hint (hidden := true) "Try `by_contra hlt`, then `have hlt' : L < s n := not_le.mp {hlt}`."
  by_contra hlt
  have hlt' : L < s n := not_le.mp hlt
  hint "Choose a tolerance that forces nearby terms below `s n`."
  hint (hidden := true) "Use the tolerance `ε = s n - L`."
  hint (hidden := true) "Try `obtain ⟨N, hN⟩ := {h} (s n - L) (by linarith)`."
  obtain ⟨N, hN⟩ := h (s n - L) (by linarith)
  hint "Find an index where `{hN}` applies and `{hmono}` compares with `s n`."
  hint (hidden := true) "Look at the index `max N n`."
  hint (hidden := true) "Try `have h1 := {hN} (max N n) (le_max_left N n)` and `have h2 := {hmono} n (max N n) (le_max_right N n)`."
  have h1 := hN (max N n) (le_max_left N n)
  have h2 := hmono n (max N n) (le_max_right N n)
  hint (hidden := true) "Try `rw [abs_lt] at h1`, then `linarith`."
  rw [abs_lt] at h1
  linarith

/-!
# On paper
Suppose for contradiction that $s_n > L$. Then $\varepsilon = s_n - L > 0$, so there is $N$ with $|s_m - L| < s_n - L$ for all $m \ge N$. Let $m = \max(N, n)$. Then $s_m - L < s_n - L$, so $s_m < s_n$. But $m \ge n$ and the sequence is increasing, so $s_m \ge s_n$. This contradiction shows $s_n \le L$.
-/
