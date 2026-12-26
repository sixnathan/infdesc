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
id: gym-book-4.subsequence-of-divergent
title: "A divergent sequence with a convergent subsequence"
difficulty: 2
tags: sequences convergence
needs: convergence inequalities
---

# Intro

$x_n \to L$ is `ConvergesTo x L`: for every $\varepsilon > 0$ there is $N$ with $|x_n - L| < \varepsilon$ for all $n \ge N$. A subsequence is $(x_{\varphi(i)})$ for a strictly increasing $\varphi$.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- The statement "every subsequence of a divergent sequence diverges" is false. (Book, Exercise 9.E.18) -/
theorem book4_subsequence_of_divergent : ¬ ∀ (x : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ →
    (¬ ∃ L, ConvergesTo x L) → ¬ ∃ L, ConvergesTo (fun i => x (φ i)) L := by
  hint (hidden := true) "Take $x_n = (-1)^n$ and the even-indexed terms, which are all $1$. You need to show $(-1)^n$ diverges: with $\\varepsilon = 1$, both $1$ and $-1$ would be within $1$ of $L$."
  hint (hidden := true) "`pow_mul`, `neg_one_sq` and `one_pow` evaluate $(-1)^{2N}$; `pow_succ` handles $2N + 1$. Strict monotonicity of $i \\mapsto 2i$ is `omega` after `intro a b hab; dsimp`."
  hint (hidden := true) "Try `intro h` then `have hdiv : ¬ ∃ L, ConvergesTo (fun n => (-1 : ℝ) ^ n) L`."
  intro h
  have hdiv : ¬ ∃ L, ConvergesTo (fun n => (-1 : ℝ) ^ n) L := by
    rintro ⟨L, hL⟩
    obtain ⟨N, hN⟩ := hL 1 one_pos
    have h1 := hN (2 * N) (by omega)
    have h2 := hN (2 * N + 1) (by omega)
    dsimp only at h1 h2
    rw [pow_mul, neg_one_sq, one_pow] at h1
    rw [pow_succ, pow_mul, neg_one_sq, one_pow] at h2
    rw [abs_lt] at h1 h2
    linarith
  apply h (fun n => (-1 : ℝ) ^ n) (fun i => 2 * i) (by intro a b hab; dsimp; omega) hdiv
  refine ⟨1, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  dsimp only
  rw [pow_mul, neg_one_sq, one_pow, sub_self, abs_zero]
  exact hε

/-!
# On paper
Let $x_n = (-1)^n$. It diverges: if $x_n \to L$, then for $\varepsilon = 1$ some $N$ has $|x_n - L| < 1$ for $n \ge N$; taking $n = 2N$ and $n = 2N+1$ gives $|1 - L| < 1$ and $|-1 - L| < 1$, so $2 \le |1 - L| + |L + 1| < 2$, impossible. But the subsequence $x_{2i} = 1$ is constant, so it converges to $1$. Hence a divergent sequence can have a convergent subsequence.
-/
