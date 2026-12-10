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
title: Boss: the squeeze theorem
---

# Intro

**Boss level.** The **squeeze theorem**: if $a_n \le b_n \le c_n$ for all $n$, and both $a_n$ and
$c_n$ tend to $L$, then $b_n$ tends to $L$ too.

No new tools: plan it on paper first. Recall `abs_lt : |a| < b ↔ -b < a ∧ a < b`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- **Squeeze theorem.** If $a_n \le b_n \le c_n$ for all $n$ and $a_n \to L$, $c_n \to L$,
then $b_n \to L$. -/
theorem convergence_squeeze (a b c : ℕ → ℝ) (L : ℝ) (hab : ∀ n, a n ≤ b n)
    (hbc : ∀ n, b n ≤ c n) (ha : ConvergesTo a L) (hc : ConvergesTo c L) :
    ConvergesTo b L := by
  hint "On paper: `|b n - L| < ε` means two inequalities. Which hypothesis gives the lower bound on
  `b n`, and which the upper bound? What tolerance do you need for `a` and `c`?"
  hint (hidden := true) "Let `ε > 0` be given, and use it (no halving needed!) for both `{ha}` and
  `{hc}`."
  hint (hidden := true) "`intro ε hε`, then `obtain ⟨N₁, h1⟩ := {ha} ε {hε}` and the same for `{hc}`."
  intro ε hε
  obtain ⟨N₁, h1⟩ := ha ε hε
  obtain ⟨N₂, h2⟩ := hc ε hε
  hint "Make both bounds available at the same index."
  hint (hidden := true) "`use max N₁ N₂`, then `intro n hn` and `rw [ge_iff_le, max_le_iff] at hn`."
  use max N₁ N₂
  intro n hn
  rw [ge_iff_le, max_le_iff] at hn
  hint (hidden := true) "Specialise: `have h1n := h1 n hn.1` and `have h2n := h2 n hn.2`."
  have h1n := h1 n hn.1
  have h2n := h2 n hn.2
  hint "Turn all the magnitude bounds into plain inequalities."
  hint (hidden := true) "Unpack all three magnitudes at once: `rw [abs_lt] at {h1n} {h2n} ⊢`."
  rw [abs_lt] at h1n h2n ⊢
  hint "Everything is now linear, once `{hab}` and `{hbc}` are specialised to `n`."
  hint (hidden := true) "Bring in `{hab} n` and `{hbc} n` with `have`, then `constructor` and
  `linarith` twice."
  have := hab n
  have := hbc n
  constructor
  · linarith
  · linarith

/-!
# Conclusion

Congratulations! You can now write ε–N proofs: choose the tolerance, choose `N` from the
hypotheses (taking a maximum when there are several), and estimate.

The squeeze theorem is how many famous limits are computed in practice: trap the sequence
between two simpler ones.
-/
