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
goal_form: intro hL hM
---

# Intro

A sequence has at most one limit, so you may speak of *the* limit. New lemmas:

```
abs_pos : 0 < |a| ↔ a ≠ 0
sub_ne_zero : a - b ≠ 0 ↔ a ≠ b
abs_sub_le a b c : |a - c| ≤ |a - b| + |b - c|
```

> `abs_sub_comm a b : |a - b| = |b - a|` comes from the Inequalities world.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- Uniqueness of limits: if $a_n \to L$ and $a_n \to M$ then $L = M$. -/
theorem convergence_unique (a : ℕ → ℝ) (L M : ℝ) :
    ConvergesTo a L → ConvergesTo a M → L = M := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hL hM`."
  intro hL hM
  hint "Plan: if `L ≠ M`, pick a tolerance too small to be near both."
  hint (hidden := true) "Try `by_contra hne`."
  by_contra hne
  hint "The tolerance comes from the gap `|L - M|`. What do you need?"
  hint (hidden := true) "It is positive, by `abs_pos` and `sub_ne_zero`."
  hint (hidden := true) "Try `have hpos : 0 < |L - M| := abs_pos.mpr (sub_ne_zero.mpr {hne})`."
  have hpos : 0 < |L - M| := abs_pos.mpr (sub_ne_zero.mpr hne)
  hint "Apply both hypotheses. Which `ε` keeps a term from nearing both?"
  hint (hidden := true) "Half the gap: `ε = |L - M| / 2`."
  hint (hidden := true) "Try `obtain ⟨N₁, h1⟩ := {hL} (|L - M| / 2) (by linarith)`, and likewise for `{hM}`."
  obtain ⟨N₁, h1⟩ := hL (|L - M| / 2) (by linarith)
  obtain ⟨N₂, h2⟩ := hM (|L - M| / 2) (by linarith)
  hint "Pick one index where both `{h1}` and `{h2}` apply."
  hint (hidden := true) "Use the index `max N₁ N₂`."
  hint (hidden := true) "Try `have ha := {h1} (max N₁ N₂) (le_max_left N₁ N₂)`, and `hb` likewise with `le_max_right`."
  have ha := h1 (max N₁ N₂) (le_max_left N₁ N₂)
  have hb := h2 (max N₁ N₂) (le_max_right N₁ N₂)
  hint "Bound `|L - M|` by going through the term `a (max N₁ N₂)`."
  hint (hidden := true) "Use the triangle inequality `abs_sub_le` with that stopover."
  hint (hidden := true) "Try `have ht := abs_sub_le L (a (max N₁ N₂)) M`."
  have ht := abs_sub_le L (a (max N₁ N₂)) M
  hint "Compare the terms in `{ht}` with those in `{ha}` carefully."
  hint (hidden := true) "`{ht}` has `|L - a …|`, `{ha}` has `|a … - L|`. Use `abs_sub_comm`."
  hint (hidden := true) "Try `rw [abs_sub_comm L (a (max N₁ N₂))] at {ht}`."
  rw [abs_sub_comm L (a (max N₁ N₂))] at ht
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

The choice $ε = \frac{|L-M|}{2}$ is typical: a tolerance so small that the two eventual
statements cannot both hold.

# On paper
Suppose for contradiction that $L \ne M$. Then $\varepsilon = \frac{|L - M|}{2} > 0$. Since $a_n \to L$ there is $N_1$ with $|a_n - L| < \varepsilon$ for $n \ge N_1$, and since $a_n \to M$ there is $N_2$ with $|a_n - M| < \varepsilon$ for $n \ge N_2$. Let $n = \max(N_1, N_2)$. By the triangle inequality,
$$|L - M| \le |L - a_n| + |a_n - M| < \varepsilon + \varepsilon = |L - M|,$$
which is impossible. Hence $L = M$.
-/
