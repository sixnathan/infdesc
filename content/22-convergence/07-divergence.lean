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
id: convergence.divergence
title: A divergent sequence
new_theorems: neg_one_pow_eq_or
---

# Intro

A sequence *diverges* if it converges to no `L` at all. The standard example is $(-1)^n$.

```
rcases neg_one_pow_eq_or ℝ n with hp | hp
```

splits into the cases `(-1) ^ n = 1` and `(-1) ^ n = -1`. `abs_lt` unpacks `|a| < b` into
`-b < a ∧ a < b`.

> To avoid `(fun n => …) k` in a hypothesis, state its type: `have h : |(-1 : ℝ) ^ k - x| < δ := hk k (by norm_num)`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- The sequence $(-1)^n$ diverges. -/
theorem convergence_divergence : ¬ ∃ L, ConvergesTo (fun n => (-1 : ℝ) ^ n) L := by
  hint "The goal is a negation. Suppose the sequence converges to some `L`."
  hint (hidden := true) "Try `rintro ⟨L, h⟩`."
  rintro ⟨L, h⟩
  hint "The terms are `2` apart. Which `ε` keeps both from `L`?"
  hint (hidden := true) "Use `ε = 1`."
  hint (hidden := true) "Try `obtain ⟨N, hN⟩ := {h} 1 (by norm_num)`."
  obtain ⟨N, hN⟩ := h 1 (by norm_num)
  hint "Find two terms beyond `N`, one `1` and the other `-1`."
  hint (hidden := true) "Look at the indices `N` and `N + 1`."
  hint (hidden := true) "Try `have h1 : |(-1 : ℝ) ^ N - L| < 1 := {hN} N (by norm_num)`, and `h2` likewise for `N + 1`."
  have h1 : |(-1 : ℝ) ^ N - L| < 1 := hN N (by norm_num)
  have h2 : |(-1 : ℝ) ^ (N + 1) - L| < 1 := hN (N + 1) (by norm_num)
  hint "How is `(-1) ^ (N + 1)` related to `(-1) ^ N`?"
  hint (hidden := true) "`ring` proves `(-1) ^ (N + 1) = -(-1) ^ N`. Rewrite `{h2}` with it."
  hint (hidden := true) "Try `have e : (-1 : ℝ) ^ (N + 1) = -(-1) ^ N := by ring`, then `rw [e] at {h2}`."
  have e : (-1 : ℝ) ^ (N + 1) = -(-1) ^ N := by ring
  rw [e] at h2
  hint "`(-1) ^ N` is unknown, but it has only two possible values."
  hint (hidden := true) "Try `rcases neg_one_pow_eq_or ℝ N with hp | hp`."
  rcases neg_one_pow_eq_or ℝ N with hp | hp
  · hint "Turn `{h1}` and `{h2}` into plain inequalities about `L`."
    hint (hidden := true) "Substitute `{hp}`, unpack with `abs_lt`, then compute."
    hint (hidden := true) "Try `rw [{hp}] at {h1} {h2}`, `rw [abs_lt] at {h1} {h2}`, `norm_num at {h1} {h2}`."
    rw [hp] at h1 h2
    rw [abs_lt] at h1 h2
    norm_num at h1 h2
    hint (hidden := true) "Try `linarith`."
    linarith
  · rw [hp] at h1 h2
    rw [abs_lt] at h1 h2
    norm_num at h1 h2
    linarith

/-!
# Conclusion

The idea generalises: two subsequences with different limits force a sequence to diverge.

# On paper
Suppose for contradiction that $(-1)^n \to L$ for some real $L$. Taking $\varepsilon = 1$, there is $N$ with $|(-1)^n - L| < 1$ for all $n \ge N$. Apply this to $n = N$ and $n = N + 1$, and note $(-1)^{N+1} = -(-1)^N$. Now $(-1)^N$ is $1$ or $-1$. In either case, one of the two terms is $1$ and the other is $-1$, so $|1 - L| < 1$ and $|-1 - L| < 1$. The first gives $L > 0$ and the second gives $L < 0$, a contradiction. Hence the sequence diverges.
-/
