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
id: convergence.unique
title: Limits are unique
new_theorems: abs_pos sub_ne_zero abs_sub_le
---

# Intro

A sequence cannot converge to two different limits. This is what lets us speak of *the* limit.

**Informal proof.** Suppose $a_n \to L$ and $a_n \to M$ with $L \ne M$. Let
$ε = \frac{|L - M|}{2} > 0$. Eventually $|a_n - L| < ε$, and eventually $|a_n - M| < ε$; pick $n$
where both hold. Then, by the triangle inequality,

$$|L - M| \le |L - a_n| + |a_n - M| < 2ε = |L - M|,$$

a contradiction.

New lemmas:

* `abs_pos : 0 < |a| ↔ a ≠ 0`
* `sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`
* `abs_sub_le a b c : |a - c| ≤ |a - b| + |b - c|` (triangle inequality with a stopover at `b`)

You will also want `abs_sub_comm a b : |a - b| = |b - a|` from the Inequalities world.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- **Uniqueness of limits.** If $a_n \to L$ and $a_n \to M$ then $L = M$. -/
theorem convergence_unique (a : ℕ → ℝ) (L M : ℝ) (hL : ConvergesTo a L) (hM : ConvergesTo a M) :
    L = M := by
  hint "Argue by contradiction: `by_contra hne`."
  by_contra hne
  hint "Show the gap is positive:
  `have hpos : 0 < |L - M| := abs_pos.mpr (sub_ne_zero.mpr {hne})`."
  have hpos : 0 < |L - M| := abs_pos.mpr (sub_ne_zero.mpr hne)
  hint "Apply both hypotheses with `ε = |L - M| / 2`:
  `obtain ⟨N₁, h1⟩ := {hL} (|L - M| / 2) (by linarith)`, and the same for `{hM}`."
  obtain ⟨N₁, h1⟩ := hL (|L - M| / 2) (by linarith)
  obtain ⟨N₂, h2⟩ := hM (|L - M| / 2) (by linarith)
  hint "Use the index `max N₁ N₂`:
  `have ha := {h1} (max N₁ N₂) (le_max_left N₁ N₂)` and `hb` likewise with `le_max_right`."
  have ha := h1 (max N₁ N₂) (le_max_left N₁ N₂)
  have hb := h2 (max N₁ N₂) (le_max_right N₁ N₂)
  hint "Now the triangle inequality via the stopover `a (max N₁ N₂)`:
  `have ht := abs_sub_le L (a (max N₁ N₂)) M`."
  have ht := abs_sub_le L (a (max N₁ N₂)) M
  hint "`{ht}` contains `|L - a (max N₁ N₂)|`, but `{ha}` is about `|a (max N₁ N₂) - L|`.
  Flip it: `rw [abs_sub_comm L (a (max N₁ N₂))] at {ht}`."
  rw [abs_sub_comm L (a (max N₁ N₂))] at ht
  hint (hidden := true) "`linarith`"
  linarith

/-!
# Conclusion

The choice $ε = \frac{|L-M|}{2}$ is typical: pick the tolerance so small that the two
"eventually" statements cannot both be true.
-/
