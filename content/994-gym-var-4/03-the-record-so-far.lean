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
id: gym-var-4.the-record-so-far
title: "The record so far"
family: The past fades
difficulty: 3
tags: limits bounds
needs: convergence peano
goal_form: intro h
---
-/

/-- A real sequence $(a_n)$ *grows slowly*: for every $\varepsilon > 0$, $a_n \le \varepsilon n$ for all large $n$. Then its running maximum $\max(a_0, \dots, a_n)$ grows slowly as well: for every $\varepsilon > 0$ there is $N$ such that for all $n \ge N$ and all $i \le n$, $a_i \le \varepsilon n$. -/
theorem gym_var_4_the_record_so_far (a : ℕ → ℝ) :
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, a n ≤ ε * n) → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i ≤ n, a i ≤ ε * n := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "The record may have been set long ago or recently. Which of the two cases does the hypothesis say something about?"
  hint (hidden := true) "With the $N$ of the hypothesis: if $i ≥ N$, then $a_i ≤ ε i ≤ ε n$. The finitely many $a_i$ with $i < N$ have an upper bound $C$, and $ε n ≥ C$ for large $n$."
  hint (hidden := true) "Show `∀ m : ℕ, ∃ C : ℝ, ∀ i < m, a i ≤ C` by induction on `m`, with `max` in the step."
  hint (hidden := true) "Try `have bound : ∀ m : ℕ, ∃ C : ℝ, ∀ i < m, a i ≤ C := by`."
  have bound : ∀ m : ℕ, ∃ C : ℝ, ∀ i < m, a i ≤ C := by
    intro m
    induction m with
    | zero => exact ⟨0, fun i hi => absurd hi (by omega)⟩
    | succ m ih =>
      obtain ⟨C, hC⟩ := ih
      use max C (a m)
      intro i hi
      by_cases him : i = m
      · rw [him]
        exact le_max_right _ _
      · exact le_trans (hC i (by omega)) (le_max_left _ _)
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  obtain ⟨C, hC⟩ := bound N
  obtain ⟨K, hK⟩ := exists_nat_gt (C / ε)
  use K
  intro n hn i hi
  by_cases hiN : i < N
  · have h1 : C < K * ε := (div_lt_iff₀ hε).mp hK
    have h2 : (K : ℝ) ≤ n := by exact_mod_cast hn
    have h3 := hC i hiN
    nlinarith
  · have h1 := hN i (by omega)
    have h2 : (i : ℝ) ≤ n := by exact_mod_cast hi
    nlinarith

/-!
# Conclusion
Sums became maxima, so "add the two parts" is replaced by "treat the two cases". The cut at $N$ survives; a finite past no longer has a sum to fade, but it still has a bound.

# On paper
*Finitely many terms are bounded.* For every $m$ there is $C$ with $a_i \le C$ for all $i < m$, by induction on $m$: for $m = 0$ there is nothing to check; if $C$ works for $m$, then $\max(C, a_m)$ works for $m + 1$.

Let $\varepsilon > 0$. By hypothesis there is $N$ with $a_i \le \varepsilon i$ for all $i \ge N$. Let $C$ be a bound for $a_0, \dots, a_{N-1}$, and choose a natural number $K > C/\varepsilon$. Let $n \ge K$ and $i \le n$.

- If $i < N$, then $a_i \le C < \varepsilon K \le \varepsilon n$.
- If $i \ge N$, then $a_i \le \varepsilon i \le \varepsilon n$, because $i \le n$ and $\varepsilon > 0$.

In both cases $a_i \le \varepsilon n$, so $K$ has the required property.
-/
