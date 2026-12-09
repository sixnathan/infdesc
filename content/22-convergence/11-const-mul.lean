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

**Scratch work.** $|c a_n - cL| = |c|\,|a_n - L|$. If we make $|a_n - L| < \frac{ε}{|c| + 1}$,
then $|c|\,|a_n - L| \le (|c| + 1)\,|a_n - L| < ε$. (We divide by $|c| + 1$ rather than $|c|$ so
as not to worry about $c = 0$.)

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
  intro ε hε
  hint "Record that `0 < |c| + 1` (`positivity` proves it)."
  have hc : 0 < |c| + 1 := by positivity
  hint "Apply `{ha}` with the tolerance from the scratch work:
  `obtain ⟨N, hN⟩ := {ha} (ε / (|c| + 1)) (by positivity)`."
  obtain ⟨N, hN⟩ := ha (ε / (|c| + 1)) (by positivity)
  use N
  intro n hn
  have h := hN n hn
  hint "Factor out `c` and split the magnitude:
  `have key : c * a n - c * L = c * (a n - L) := by ring`, then `rw [key, abs_mul]`."
  have key : c * a n - c * L = c * (a n - L) := by ring
  rw [key, abs_mul]
  hint "Clear the fraction in `{h}`: `rw [lt_div_iff₀ {hc}] at {h}`."
  rw [lt_div_iff₀ hc] at h
  hint "Compare `|c| * |a n - L|` with `(|c| + 1) * |a n - L|` using `gcongr`:
  `have h2 : |c| * |a n - L| ≤ (|c| + 1) * |a n - L| := by gcongr`. It will leave you the
  comparison `|c| ≤ |c| + 1`, which `linarith` proves."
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
