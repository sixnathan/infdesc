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

A sequence **diverges** if it converges to no `L` at all. The sequence $1, -1, 1, -1, \dots$,
that is $a_n = (-1)^n$, is the standard example.

**Informal proof.** Suppose $a_n \to L$. Take $ε = 1$: there is $N$ with $|a_n - L| < 1$ for all
$n \ge N$. Then both $a_N$ and $a_{N+1}$ lie within $1$ of $L$. But one of them is $1$ and the
other is $-1$, which are $2$ apart: $|1 - L| < 1$ and $|-1 - L| < 1$ force $0 < L$ and $L < 0$.

Lemmas you will need:

* `neg_one_pow_eq_or ℝ n : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1`
* the identity $(-1)^{N+1} = -(-1)^N$, which `ring` proves
* `abs_lt : |a| < b ↔ -b < a ∧ a < b` (from the Inequalities world) unpacks a magnitude bound.

When you specialise the hypothesis, Lean would show the term as `(fun n => (-1) ^ n) N`. Give
the type you want explicitly instead, e.g.
`have h1 : |(-1 : ℝ) ^ N - L| < 1 := hN N (by norm_num)`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- The sequence $(-1)^n$ diverges. -/
theorem convergence_divergence : ¬ ∃ L, ConvergesTo (fun n => (-1 : ℝ) ^ n) L := by
  hint "Assume it converges, to `L`: `rintro ⟨L, h⟩`."
  rintro ⟨L, h⟩
  hint "Use `ε = 1`: `obtain ⟨N, hN⟩ := {h} 1 (by norm_num)`."
  obtain ⟨N, hN⟩ := h 1 (by norm_num)
  hint "Look at the terms with index `N` and `N + 1`:
  `have h1 : |(-1 : ℝ) ^ N - L| < 1 := {hN} N (by norm_num)` and similarly `h2` for `N + 1`."
  have h1 : |(-1 : ℝ) ^ N - L| < 1 := hN N (by norm_num)
  have h2 : |(-1 : ℝ) ^ (N + 1) - L| < 1 := hN (N + 1) (by norm_num)
  hint "Express the next power through the previous one:
  `have e : (-1 : ℝ) ^ (N + 1) = -(-1) ^ N := by ring`, then `rw [e] at {h2}`."
  have e : (-1 : ℝ) ^ (N + 1) = -(-1) ^ N := by ring
  rw [e] at h2
  hint "Now split on the value of `(-1) ^ N`: `rcases neg_one_pow_eq_or ℝ N with hp | hp`."
  rcases neg_one_pow_eq_or ℝ N with hp | hp
  · hint "Substitute, unpack the bars and compute:
    `rw [{hp}] at {h1} {h2}`, `rw [abs_lt] at {h1} {h2}`, `norm_num at {h1} {h2}`."
    rw [hp] at h1 h2
    rw [abs_lt] at h1 h2
    norm_num at h1 h2
    hint (hidden := true) "`linarith`"
    linarith
  · rw [hp] at h1 h2
    rw [abs_lt] at h1 h2
    norm_num at h1 h2
    linarith

/-!
# Conclusion

The idea generalises: if a sequence has two subsequences with different limits, it diverges.
-/
