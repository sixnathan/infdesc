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
---

# Intro

**Limit law for constant multiples.** If $a_n \to L$ then $c\,a_n \to cL$.

New lemma, the mirror image of `div_lt_iff₀`:

* `lt_div_iff₀ (hc : 0 < c) : a < b / c ↔ a * c < b`

From the Inequalities world you will want `abs_mul a b : |a * b| = |a| * |b|`, and `gcongr`, which
proves an inequality between expressions of the same shape by comparing the parts that differ
(leaving you any comparison it cannot settle).
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $a_n \to L$, then $c\,a_n \to cL$. -/
theorem convergence_const_mul (a : ℕ → ℝ) (L c : ℝ) (ha : ConvergesTo a L) :
    ConvergesTo (fun n => c * a n) (c * L) := by
  hint "Scratch work first: how is `|c * a n - c * L|` related to `|a n - L|`? So how small
  must `|a n - L|` be?"
  hint (hidden := true) "`|c * a n - c * L| = |c| * |a n - L|`, so make `|a n - L| < ε / (|c| + 1)`.
  (Dividing by `|c| + 1` rather than `|c|` avoids worrying about `c = 0`.) Start with
  `intro ε hε`."
  intro ε hε
  hint "You will divide by `|c| + 1`. What do you need to know about it?"
  hint (hidden := true) "Record that `0 < |c| + 1`; `positivity` proves it."
  hint (hidden := true) "`have hc : 0 < |c| + 1 := by positivity`"
  have hc : 0 < |c| + 1 := by positivity
  hint "Apply `{ha}` with the tolerance from your scratch work."
  hint (hidden := true) "`obtain ⟨N, hN⟩ := {ha} (ε / (|c| + 1)) (by positivity)`"
  obtain ⟨N, hN⟩ := ha (ε / (|c| + 1)) (by positivity)
  hint (hidden := true) "`use N`, `intro n hn`, then `have h := hN n hn`."
  use N
  intro n hn
  have h := hN n hn
  hint "Make `|a n - L|` appear in the goal."
  hint (hidden := true) "Factor out `c` with `ring`, then split the magnitude with `abs_mul`."
  hint (hidden := true) "`have key : c * a n - c * L = c * (a n - L) := by ring`, then
  `rw [key, abs_mul]`."
  have key : c * a n - c * L = c * (a n - L) := by ring
  rw [key, abs_mul]
  hint "`{h}` has a fraction in it. Get rid of it."
  hint (hidden := true) "`rw [lt_div_iff₀ {hc}] at {h}`"
  rw [lt_div_iff₀ hc] at h
  hint "Now `{h}` bounds `|a n - L| * (|c| + 1)`, but the goal has `|c| * |a n - L|`. Compare them."
  hint (hidden := true) "Compare `|c| * |a n - L|` with `(|c| + 1) * |a n - L|` using `gcongr`.
  It will leave you the comparison `|c| ≤ |c| + 1`, which `linarith` proves."
  hint (hidden := true) "`have h2 : |c| * |a n - L| ≤ (|c| + 1) * |a n - L| := by`, then on the
  next lines `gcongr` and `linarith`."
  have h2 : |c| * |a n - L| ≤ (|c| + 1) * |a n - L| := by
    gcongr
    linarith
  hint (hidden := true) "`linarith` combines `{h}` and `{h2}`."
  linarith

/-!
# Conclusion

Together with the previous level: limits respect linear combinations. The product law
$a_n b_n \to LM$ is proved in the same spirit, using that convergent sequences are bounded.
-/
