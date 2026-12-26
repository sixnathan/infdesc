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
id: gym-book-4.geometric-parity
title: "Even and odd values of a geometric variable"
difficulty: 2
tags: series
needs: series inequalities
goal_form: intro hp0 hp1 hgeom
---

# Intro

If $X \sim \mathrm{Geom}(p)$ on $\mathbb{N}$ then $P\{X = k\} = p(1-p)^k$; summing over even or odd $k$ gives the two series below. The geometric series, $\sum_k c\,r^k = \frac{c}{1 - r}$ for $0 \le r < 1$, is the hypothesis `hgeom`.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- For $0 < p \le 1$: $\displaystyle\sum_{k \ge 0} p(1-p)^{2k} = \frac{1}{2 - p}$ and $\displaystyle\sum_{k \ge 0} p(1-p)^{2k+1} = \frac{1 - p}{2 - p}$. That is, $P\{X \text{ even}\} = \frac{1}{2-p}$ and $P\{X \text{ odd}\} = \frac{1-p}{2-p}$. (Book, Exercise 11.2.30) -/
theorem book4_geometric_parity (p : ℝ) :
    0 < p → p ≤ 1 → (∀ c r : ℝ, 0 ≤ r → r < 1 → ConvergesTo (partialSum (fun k => c * r ^ k)) (c / (1 - r))) → ConvergesTo (partialSum (fun k => p * (1 - p) ^ (2 * k))) (1 / (2 - p)) ∧
    ConvergesTo (partialSum (fun k => p * (1 - p) ^ (2 * k + 1))) ((1 - p) / (2 - p)) := by
  hint (hidden := true) "Try `intro hp0 hp1 hgeom`."
  intro hp0 hp1 hgeom
  hint (hidden := true) "Both are geometric series with ratio $q = (1-p)^2$, and $0 \\le q < 1$. What is $1 - q$?"
  hint (hidden := true) "Write each term as a constant times $q^k$ (a function equality: `funext`, `pow_mul`, `pow_succ`), and write each limit as a constant over $1 - q$ (`field_simp`, `ring`). Then use `hgeom`."
  hint (hidden := true) "Try `have hq : (1 - p) ^ 2 < 1 := by nlinarith`."
  have hq : (1 - p) ^ 2 < 1 := by nlinarith
  have h2p : 0 < 2 - p := by linarith
  have hden : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
  have ev : (fun k : ℕ => p * (1 - p) ^ (2 * k)) = fun k => p * ((1 - p) ^ 2) ^ k := by
    funext k
    rw [pow_mul]
  have od : (fun k : ℕ => p * (1 - p) ^ (2 * k + 1)) = fun k => (p * (1 - p)) * ((1 - p) ^ 2) ^ k := by
    funext k
    rw [pow_succ, pow_mul]
    ring
  have L1 : 1 / (2 - p) = p / (1 - (1 - p) ^ 2) := by
    rw [hden]
    field_simp
  have L2 : (1 - p) / (2 - p) = (p * (1 - p)) / (1 - (1 - p) ^ 2) := by
    rw [hden]
    field_simp
  constructor
  · rw [ev, L1]
    exact hgeom p ((1 - p) ^ 2) (sq_nonneg (1 - p)) hq
  · rw [od, L2]
    exact hgeom (p * (1 - p)) ((1 - p) ^ 2) (sq_nonneg (1 - p)) hq

/-!
# On paper
Let $q = (1-p)^2$. Since $0 \le 1 - p < 1$, we have $0 \le q < 1$, and $1 - q = 2p - p^2 = p(2 - p)$. Since $(1-p)^{2k} = q^k$ and $(1-p)^{2k+1} = (1-p)q^k$, the geometric series gives
$$\sum_{k\ge0} p(1-p)^{2k} = \frac{p}{1 - q} = \frac{p}{p(2-p)} = \frac{1}{2-p}, \qquad \sum_{k\ge0} p(1-p)^{2k+1} = \frac{p(1-p)}{1-q} = \frac{1-p}{2-p}.$$
The two add up to $1$, as they should.
-/
