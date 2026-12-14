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
title: "Is a geometric variable even?"
difficulty: 3
tags: probability series
---

# Intro

If $X \sim \mathrm{Geom}(p)$ on $\mathbb{N}$ then $P\{X = k\} = p(1-p)^k$; summing over even or odd $k$ gives the sums below. We assume $p > 0$.
-/

/-- For $0 < p \le 1$: $\displaystyle\sum_{k \ge 0} p(1-p)^{2k} = \frac{1}{2 - p}$ and $\displaystyle\sum_{k \ge 0} p(1-p)^{2k+1} = \frac{1 - p}{2 - p}$. That is, $P\{X \text{ even}\} = \frac{1}{2-p}$ and $P\{X \text{ odd}\} = \frac{1-p}{2-p}$. (Book, Exercise 11.2.30) -/
theorem book4_geometric_parity (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, p * (1 - p) ^ (2 * k) = 1 / (2 - p) ∧
    ∑' k : ℕ, p * (1 - p) ^ (2 * k + 1) = (1 - p) / (2 - p) := by
  hint (hidden := true) "Both are geometric series with ratio $q = (1-p)^2 \\in [0, 1)$, and $1 - q = p(2 - p)$."
  hint (hidden := true) "Rewrite each summand as a constant times $q^k$ (prove the function equality with `funext`, `pow_succ`, `pow_mul`), then `tsum_mul_left` and `tsum_geometric_of_lt_one`."
  hint (hidden := true) "Try `have h1 : (1 - p) ^ 2 < 1 := by nlinarith`."
  have h1 : (1 - p) ^ 2 < 1 := by nlinarith
  have hg := tsum_geometric_of_lt_one (sq_nonneg (1 - p)) h1
  have h2p : 0 < 2 - p := by linarith
  have hden : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
  have ev : (fun k : ℕ => p * (1 - p) ^ (2 * k)) = fun k => p * ((1 - p) ^ 2) ^ k := by
    funext k
    rw [pow_mul]
  have od : (fun k : ℕ => p * (1 - p) ^ (2 * k + 1)) = fun k => (p * (1 - p)) * ((1 - p) ^ 2) ^ k := by
    funext k
    rw [pow_succ, pow_mul]
    ring
  constructor
  · rw [ev, tsum_mul_left, hg, hden]
    field_simp
  · rw [od, tsum_mul_left, hg, hden]
    field_simp

/-!
# On paper
Let $q = (1-p)^2$. Since $0 \le 1 - p < 1$, we have $0 \le q < 1$, so $\sum_{k \ge 0} q^k = \frac{1}{1 - q}$, and $1 - q = 2p - p^2 = p(2 - p)$. Hence
$$\sum_{k\ge0} p(1-p)^{2k} = p\sum_{k \ge 0} q^k = \frac{p}{p(2-p)} = \frac{1}{2-p},$$
and similarly $\sum_{k\ge0} p(1-p)^{2k+1} = p(1-p)\sum_{k\ge0} q^k = \frac{1-p}{2-p}$. The two add up to $1$, as they should.
-/
