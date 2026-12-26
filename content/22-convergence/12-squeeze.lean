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
id: convergence.squeeze
title: The squeeze theorem
goal_form: intro hab hbc ha hc
---

# Intro

The *squeeze theorem*. No new tools: plan it on paper first.

> Recall `abs_lt : |a| < b ↔ -b < a ∧ a < b`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- Squeeze theorem: if $a_n \le b_n \le c_n$ for all $n$ and $a_n \to L$, $c_n \to L$, then $b_n \to L$. -/
theorem convergence_squeeze (a b c : ℕ → ℝ) (L : ℝ) :
    (∀ n, a n ≤ b n) → (∀ n, b n ≤ c n) → ConvergesTo a L → ConvergesTo c L → ConvergesTo b L := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hab hbc ha hc`."
  intro hab hbc ha hc
  hint "`|b n - L| < ε` is two inequalities. Which hypothesis gives each?"
  hint (hidden := true) "Use `ε` itself, no halving, for `{ha}` and `{hc}`."
  hint (hidden := true) "Try `intro ε hε`, then `obtain ⟨N₁, h1⟩ := {ha} ε {hε}`, and likewise for `{hc}`."
  intro ε hε
  obtain ⟨N₁, h1⟩ := ha ε hε
  obtain ⟨N₂, h2⟩ := hc ε hε
  hint "Make both bounds available at the same index."
  hint (hidden := true) "Try `use max N₁ N₂`, `intro n hn`, `rw [ge_iff_le, max_le_iff] at hn`."
  use max N₁ N₂
  intro n hn
  rw [ge_iff_le, max_le_iff] at hn
  hint (hidden := true) "Try `have h1n := h1 n hn.1` and `have h2n := h2 n hn.2`."
  have h1n := h1 n hn.1
  have h2n := h2 n hn.2
  hint "Turn all the magnitude bounds into plain inequalities."
  hint (hidden := true) "Try `rw [abs_lt] at {h1n} {h2n} ⊢`."
  rw [abs_lt] at h1n h2n ⊢
  hint "Everything is linear once `{hab}` and `{hbc}` are specialised to `n`."
  hint (hidden := true) "Try `have := {hab} n`, `have := {hbc} n`, `constructor`, then `linarith` twice."
  have := hab n
  have := hbc n
  constructor
  · linarith
  · linarith

/-!
# Conclusion

Many famous limits are computed this way: trap the sequence between two simpler ones.

# On paper
Let $\varepsilon > 0$. Since $a_n \to L$ there is $N_1$ with $|a_n - L| < \varepsilon$ for $n \ge N_1$, and since $c_n \to L$ there is $N_2$ with $|c_n - L| < \varepsilon$ for $n \ge N_2$. Let $N = \max(N_1, N_2)$ and $n \ge N$. Then
$$L - \varepsilon < a_n \le b_n \le c_n < L + \varepsilon,$$
so $-\varepsilon < b_n - L < \varepsilon$, that is, $|b_n - L| < \varepsilon$. Hence $b_n \to L$.
-/
