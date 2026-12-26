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
id: gym-var-4.half-forgotten
title: "Half forgotten"
family: The past fades
difficulty: 3
tags: limits recurrences
needs: series inequalities
goal_form: intro hx hstep he
---

# Intro

`ConvergesTo a L`: for every `ε > 0` there is `N` with $|a_n - L| < ε$ for all `n ≥ N`. Lemmas about small powers exist: `exists_pow_lt_of_lt_one`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- A tank holds $x_n \ge 0$ litres on day $n$. Every day at least half of the content leaks out and then at most $e_n$ litres are added: $x_{n+1} \le \frac{x_n}{2} + e_n$. If the real sequence $(e_n)$ converges to $0$, then so does $(x_n)$. -/
theorem gym_var_4_half_forgotten (x e : ℕ → ℝ) :
    (∀ n, 0 ≤ x n) → (∀ n, x (n + 1) ≤ x n / 2 + e n) → ConvergesTo e 0 → ConvergesTo x 0 := by
  hint (hidden := true) "Try `intro hx hstep he`."
  intro hx hstep he
  hint (hidden := true) "Suppose that $e_n ≤ δ$ from day $N$ on. Below what level does the tank end up, and how fast does it get there?"
  hint (hidden := true) "Cut at the day $N$ after which $e_n < ε/4$. What was in the tank on day $N$ halves again and again; what came later never adds up to more than $ε/2$."
  hint (hidden := true) "Show `∀ k, x (N + k) ≤ ε / 2 + x N * (1 / 2) ^ k` by induction on `k`. Then choose `K` with $(1/2)^K$ small compared with $x_N$."
  hint (hidden := true) "Try `intro ε hε`, then `obtain ⟨N, hN⟩ := he (ε / 4) (by positivity)`."
  intro ε hε
  obtain ⟨N, hN⟩ := he (ε / 4) (by positivity)
  have key : ∀ k, x (N + k) ≤ ε / 2 + x N * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, pow_zero]
      linarith
    | succ k ih =>
      have h1 := hstep (N + k)
      have h2 := (abs_lt.mp (hN (N + k) (by omega))).2
      rw [← Nat.add_assoc, pow_succ]
      linarith
  have hd : 0 < ε / 2 / (x N + 1) := div_pos (by linarith) (by linarith [hx N])
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
  use N + K
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  have hk : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hsmall : (1 / 2 : ℝ) ^ k * (x N + 1) < ε / 2 :=
    (lt_div_iff₀ (by linarith [hx N])).mp (lt_of_le_of_lt hk hK)
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  rw [sub_zero, abs_of_nonneg (hx _)]
  have := key k
  nlinarith

/-!
# Conclusion
No average in sight, yet the same cut at $N$: the past ($x_N$) fades, now geometrically instead of like $1/n$, and the recent part is at most $\varepsilon/2$. New: the recent part is no longer zero, only small.

# On paper
Let $\varepsilon > 0$. Choose $N$ with $|e_n| < \varepsilon/4$ for all $n \ge N$. Claim: for all $k$,
$$x_{N+k} \le \frac{\varepsilon}{2} + \frac{x_N}{2^k}.$$
For $k = 0$ this is clear. If it holds for $k$, then
$$x_{N+k+1} \le \frac{x_{N+k}}{2} + e_{N+k} \le \frac{\varepsilon}{4} + \frac{x_N}{2^{k+1}} + \frac{\varepsilon}{4} = \frac{\varepsilon}{2} + \frac{x_N}{2^{k+1}}.$$
Since $2^{-k} \to 0$, there is $K$ with $2^{-K}(x_N + 1) < \varepsilon/2$, and then the same holds for every $k \ge K$. So for $n = N + k \ge N + K$,
$$0 \le x_n \le \frac{\varepsilon}{2} + \frac{x_N}{2^k} < \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon.$$
Hence $x_n \to 0$.
-/
