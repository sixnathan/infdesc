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
id: convergence.const-mul
title: Constant multiples
new_theorems: lt_div_iff₀
goal_form: intro ha
---

# Intro

**Limit law for constant multiples.** If $a_n \to L$ then $c\,a_n \to cL$.

`lt_div_iff₀`, the mirror image of `div_lt_iff₀`, turns `a < b / d` into `a * d < b`, given a proof
of `0 < d`.

> From the Inequalities world: `abs_mul a b : |a * b| = |a| * |b|`, and `gcongr`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $a_n \to L$, then $c\,a_n \to cL$. -/
theorem convergence_const_mul (a : ℕ → ℝ) (L c : ℝ) :
    ConvergesTo a L → ConvergesTo (fun n => c * a n) (c * L) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro ha`."
  intro ha
  hint "Scratch work: how does `|c * a n - c * L|` relate to `|a n - L|`?"
  hint (hidden := true) "Aim for `|a n - L| < ε / (|c| + 1)`. Try `intro ε hε`."
  intro ε hε
  hint "You will divide by `|c| + 1`. What must you know about it?"
  hint (hidden := true) "It is positive; `positivity` proves it."
  hint (hidden := true) "Try `have hc : 0 < |c| + 1 := by positivity`."
  have hc : 0 < |c| + 1 := by positivity
  hint "Apply `{ha}` with the tolerance from your scratch work."
  hint (hidden := true) "Try `obtain ⟨N, hN⟩ := {ha} (ε / (|c| + 1)) (by positivity)`."
  obtain ⟨N, hN⟩ := ha (ε / (|c| + 1)) (by positivity)
  hint (hidden := true) "Try `use N`, `intro n hn`, then `have h := hN n hn`."
  use N
  intro n hn
  have h := hN n hn
  hint "Make `|a n - L|` appear in the goal."
  hint (hidden := true) "Factor out `c` with `ring`, then split with `abs_mul`."
  hint (hidden := true) "Try `have key : c * a n - c * L = c * (a n - L) := by ring`, then `rw [key, abs_mul]`."
  have key : c * a n - c * L = c * (a n - L) := by ring
  rw [key, abs_mul]
  hint "`{h}` has a fraction in it. Clear it."
  hint (hidden := true) "Try `rw [lt_div_iff₀ {hc}] at {h}`."
  rw [lt_div_iff₀ hc] at h
  hint "`{h}` bounds `|a n - L| * (|c| + 1)`; the goal has `|c| * |a n - L|`."
  hint (hidden := true) "`gcongr` compares them, leaving `|c| ≤ |c| + 1`."
  hint (hidden := true) "Try `have h2 : |c| * |a n - L| ≤ (|c| + 1) * |a n - L| := by`, then `gcongr` and `linarith`."
  have h2 : |c| * |a n - L| ≤ (|c| + 1) * |a n - L| := by
    gcongr
    linarith
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

Dividing by `|c| + 1` rather than `|c|` sidestepped the case `c = 0`. With the sum law, limits
respect linear combinations.

# On paper
Let $\varepsilon > 0$. Since $|c| + 1 > 0$, the number $\frac{\varepsilon}{|c|+1}$ is positive, so there is $N$ with $|a_n - L| < \frac{\varepsilon}{|c|+1}$ for all $n \ge N$. For such $n$,
$$|c\,a_n - cL| = |c|\,|a_n - L| \le (|c| + 1)\,|a_n - L| < \varepsilon.$$
Hence $c\,a_n \to cL$.
-/
