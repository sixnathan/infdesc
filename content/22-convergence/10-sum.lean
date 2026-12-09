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
id: convergence.sum
title: The sum of limits
---

# Intro

**Limit law for sums.** If $a_n \to L$ and $b_n \to M$ then $a_n + b_n \to L + M$.

**Informal proof.** Let $ε > 0$. Since $\frac ε2 > 0$, there are $N_1$ with $|a_n - L| < \frac ε2$
for $n \ge N_1$, and $N_2$ with $|b_n - M| < \frac ε2$ for $n \ge N_2$. Let $N = \max(N_1, N_2)$.
For $n \ge N$,

$$|(a_n + b_n) - (L + M)| = |(a_n - L) + (b_n - M)| \le |a_n - L| + |b_n - M| < \tfrac ε2 + \tfrac ε2 = ε.$$

This "$\frac{ε}{2}$ trick" — spend half the tolerance on each piece — is very common.

The estimate uses the **triangle inequality** `abs_add_le a b : |a + b| ≤ |a| + |b|`, proved in
the Inequalities world.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- If $a_n \to L$ and $b_n \to M$, then $a_n + b_n \to L + M$. -/
theorem convergence_sum (a b : ℕ → ℝ) (L M : ℝ) (ha : ConvergesTo a L) (hb : ConvergesTo b M) :
    ConvergesTo (fun n => a n + b n) (L + M) := by
  hint "`intro ε hε`, then apply `{ha}` and `{hb}` with tolerance `ε / 2`:
  `obtain ⟨N₁, h1⟩ := {ha} (ε / 2) (by linarith)`."
  intro ε hε
  obtain ⟨N₁, h1⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N₂, h2⟩ := hb (ε / 2) (by linarith)
  hint (hidden := true) "`use max N₁ N₂`, `intro n hn`, `rw [ge_iff_le, max_le_iff] at hn`."
  use max N₁ N₂
  intro n hn
  rw [ge_iff_le, max_le_iff] at hn
  have h1n := h1 n hn.1
  have h2n := h2 n hn.2
  hint "Regroup the expression inside the bars:
  `have key : a n + b n - (L + M) = (a n - L) + (b n - M) := by ring`, then `rw [key]`."
  have key : a n + b n - (L + M) = (a n - L) + (b n - M) := by ring
  rw [key]
  hint "Now the triangle inequality: `have tri := abs_add_le (a n - L) (b n - M)`."
  have tri := abs_add_le (a n - L) (b n - M)
  hint (hidden := true) "`linarith`"
  linarith

/-!
# Conclusion

The same proof, with $|a_n - L| + |b_n - M|$ replaced by a difference, shows
$a_n - b_n \to L - M$.
-/
