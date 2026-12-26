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
id: gym-var-4.averages-of-a-finite-burst
title: "Averages of a finite burst"
family: The past fades
difficulty: 2
tags: limits
needs: series inequalities
goal_form: intro h
---

# Intro

`ConvergesTo a L`: for every `ε > 0` there is `N` with $|a_n - L| < ε$ for all `n ≥ N`. In Lean the average of no terms is `0 / 0 = 0`; it plays no role.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- Let $(a_n)$ be a real sequence with $a_n = 0$ for all $n \ge M$. Then the averages $\frac{1}{n}\sum_{i=0}^{n-1} a_i$ converge to $0$. -/
theorem gym_var_4_averages_of_a_finite_burst (a : ℕ → ℝ) (M : ℕ) :
    (∀ n ≥ M, a n = 0) → ConvergesTo (fun n => (∑ i ∈ Finset.range n, a i) / n) 0 := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "What does the numerator do once $n$ is past $M$?"
  hint (hidden := true) "For $n ≥ M$ the sum is one fixed number $C$. How large must $n$ be for $|C| / n < ε$?"
  hint (hidden := true) "Show `∀ k, ∑ i ∈ Finset.range (M + k), a i = ∑ i ∈ Finset.range M, a i` by induction on `k`, with `Finset.sum_range_succ`. `exists_nat_gt` gives the bound `N`."
  hint (hidden := true) "Try `have tail : ∀ k, ∑ i ∈ Finset.range (M + k), a i = ∑ i ∈ Finset.range M, a i := by`."
  have tail : ∀ k, ∑ i ∈ Finset.range (M + k), a i = ∑ i ∈ Finset.range M, a i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc, Finset.sum_range_succ, ih, h _ (by omega), add_zero]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|∑ i ∈ Finset.range M, a i| / ε)
  use M + N
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = M + k := ⟨n - M, by omega⟩
  have hk : (N : ℝ) ≤ ((M + k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N ≤ M + k)
  have h0 : 0 ≤ |∑ i ∈ Finset.range M, a i| / ε := by positivity
  have hpos : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by linarith
  show |(∑ i ∈ Finset.range (M + k), a i) / ((M + k : ℕ) : ℝ) - 0| < ε
  rw [tail, sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  have h1 := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN hk)
  linarith

/-!
# Conclusion
The plainest form: a finite past contributes a fixed amount $C$, and dividing by $n$ makes it fade. Watch for the two halves of this argument from now on: a past that fades, and a recent part that is small.

# On paper
Let $C = \sum_{i<M} a_i$. For $n \ge M$, all the terms $a_M, \dots, a_{n-1}$ are $0$, so $\sum_{i<n} a_i = C$ (formally, by induction on $n - M$: each new term adds $0$).

Let $\varepsilon > 0$ and choose a natural number $N > |C|/\varepsilon$. Take any $n \ge M + N$. Then $n \ge N > |C|/\varepsilon \ge 0$, so $n > 0$ and $|C| < \varepsilon n$. Since $n \ge M$, the average of the first $n$ terms is $C/n$, and
$$\left|\frac{C}{n} - 0\right| = \frac{|C|}{n} < \varepsilon.$$
So the averages converge to $0$.
-/
