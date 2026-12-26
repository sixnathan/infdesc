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
id: gym-var-4.no-clock-fits
title: "No clock fits"
family: What a single move does
difficulty: 3
tags: processes termination counterexamples
needs: relations peano
---

# Intro

A strictly decreasing measure with values in ℕ forces a process to stop. Does every process that always stops have such a measure?
-/

/-- It is *not* true that for every relation $R$ on a set $X$ without infinite sequences $x_0, x_1, \dots$ with $R(x_n, x_{n+1})$ for all $n$, there is a function $\mu : X \to \mathbb{N}$ with $\mu(y) < \mu(x)$ whenever $R(x, y)$. -/
theorem gym_var_4_no_clock_fits :
    ¬ ∀ (X : Type) (R : X → X → Prop), (¬ ∃ w : ℕ → X, ∀ n, R (w n) (w (n + 1))) →
      ∃ μ : X → ℕ, ∀ x y, R x y → μ y < μ x := by
  hint (hidden := true) "If $μ$ exists, then at most $μ(x)$ steps are possible from $x$. Can a process always stop although there is no such bound?"
  hint (hidden := true) "A state from which you may jump to any natural number you like, and then count down. Whatever $μ$ gives to the first state, a longer countdown starts there."
  hint (hidden := true) "Take $X = ℕ$, let $0$ play the role of the first state, and let $R(x, y)$ mean: $y ≠ 0$, and $x = 0$ or $y < x$. Show $k ≤ μ(k + 1)$ for all $k$."
  hint (hidden := true) "Try `intro h`, then `obtain ⟨μ, hμ⟩ := h ℕ (fun x y => y ≠ 0 ∧ (x = 0 ∨ y < x)) ?_`."
  intro h
  have stops : ¬ ∃ w : ℕ → ℕ, ∀ n, w (n + 1) ≠ 0 ∧ (w n = 0 ∨ w (n + 1) < w n) := by
    rintro ⟨w, hw⟩
    have key : ∀ n, w (n + 1) + n ≤ w 1 := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        have h1 := hw n
        have h2 := hw (n + 1)
        omega
    have := key (w 1 + 1)
    omega
  obtain ⟨μ, hμ⟩ := h ℕ (fun x y => y ≠ 0 ∧ (x = 0 ∨ y < x)) stops
  have grow : ∀ k, k ≤ μ (k + 1) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      have := hμ (k + 1 + 1) (k + 1) ⟨by omega, by omega⟩
      omega
  have h1 := hμ 0 (μ 0 + 1) ⟨by omega, by omega⟩
  have h2 := grow (μ 0)
  omega

/-!
# Conclusion
The converse of the general theorem fails: a process may always stop although no natural number, fixed at the start, bounds the number of steps. (Measures in larger well-ordered sets would repair this.)

# On paper
Let $X = \mathbb{N}$ and let $R(x, y)$ mean that $y \ne 0$, and $x = 0$ or $y < x$. So from $0$ one may jump to any positive number, and from a positive number to any smaller positive number.

*No infinite sequence.* Suppose $R(w_n, w_{n+1})$ for all $n$. Then $w_n \neq 0$ for $n \ge 1$, so $w_{n+1} < w_n$ for all $n \ge 1$, and by induction $w_{n+1} + n \le w_1$ for all $n$. For $n = w_1 + 1$ this is impossible.

*No measure.* Suppose $\mu : \mathbb{N} \to \mathbb{N}$ satisfies $\mu(y) < \mu(x)$ whenever $R(x, y)$. Then $k \le \mu(k+1)$ for all $k$, by induction: $0 \le \mu(1)$, and $R(k+2, k+1)$ gives $\mu(k+2) > \mu(k+1) \ge k$. Let $M = \mu(0)$. Since $R(0, M+1)$, $\mu(M+1) < M$. But $\mu(M+1) \ge M$, a contradiction.
-/
