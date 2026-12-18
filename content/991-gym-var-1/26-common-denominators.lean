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
id: gym-var-1.common-denominators
title: "Common denominators"
difficulty: 2
tags: quantifiers rationals induction
family: The order of the quantifiers
---
-/

/-- Let $q_0, q_1, q_2, \dots$ be rational numbers. (1) For every $k \in \mathbb{N}$ there is one integer $d > 0$ such that $d\,q_i$ is an integer for all $i < k$. (2) For some sequence $q$ there is no integer $d > 0$ such that $d\,q_i$ is an integer for all $i \in \mathbb{N}$. -/
theorem gym_var1_common_denominators :
    (∀ (q : ℕ → ℚ) (k : ℕ), ∃ d : ℤ, 0 < d ∧ ∀ i < k, ∃ z : ℤ, d * q i = z) ∧
    ∃ q : ℕ → ℚ, ¬ ∃ d : ℤ, 0 < d ∧ ∀ i, ∃ z : ℤ, d * q i = z := by
  hint (hidden := true) "Each $q_i$ has its own denominator. How do you get one number that serves two of them? And infinitely many?"
  hint (hidden := true) "(1) Induct on $k$: multiply the number you have by the denominator of $q_k$. (2) You need denominators larger than any given $d$."
  hint (hidden := true) "(2) Let $q_i = \\frac{1}{i+1}$ and look at $i = d$: $\\frac{d}{d+1}$ lies strictly between $0$ and $1$."
  hint (hidden := true) "Try `constructor`, `intro q k`, `induction k with`. Useful: `Rat.mul_den_eq_num` says that `q * q.den = q.num`."
  constructor
  · intro q k
    induction k with
    | zero =>
      use 1
      constructor
      · norm_num
      · intro i hi
        omega
    | succ k ih =>
      obtain ⟨d, hd, hdi⟩ := ih
      use d * (q k).den
      constructor
      · have hden : 0 < (q k).den := (q k).den_pos
        positivity
      · intro i hi
        by_cases hik : i < k
        · obtain ⟨z, hz⟩ := hdi i hik
          use z * (q k).den
          push_cast
          rw [← hz]
          ring
        · have hik' : i = k := by omega
          use d * (q k).num
          rw [hik']
          push_cast
          rw [← Rat.mul_den_eq_num (q k)]
          ring
  · use fun i => 1 / ((i : ℚ) + 1)
    rintro ⟨d, hd, h⟩
    obtain ⟨z, hz⟩ := h d.toNat
    have hcast : ((d.toNat : ℕ) : ℚ) = (d : ℚ) := by
      have h1 : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have hz1 : (d : ℚ) * (1 / ((d.toNat : ℕ) + 1)) = z := hz
    rw [hcast] at hz1
    field_simp at hz1
    have hz' : d = z * (d + 1) := by
      have h2 : (d : ℚ) = z * (d + 1) := by linarith
      exact_mod_cast h2
    by_cases hz0 : z ≤ 0
    · nlinarith
    · have hz1 : 1 ≤ z := by omega
      nlinarith

/-!
# Conclusion
Every $q_i$ has a denominator; the question is whether one denominator serves all. For finitely many: yes, because two requirements can be met by one number, their product. For infinitely many the combining never ends.

# On paper
(1) Induction on $k$. For $k = 0$ take $d = 1$; there is nothing to check. Suppose $d > 0$ works for $q_0, \dots, q_{k-1}$, and write $q_k = \frac{a}{b}$ with $a, b \in \mathbb{Z}$, $b > 0$. Then $d' = db > 0$ works for $q_0, \dots, q_k$: for $i < k$, $d' q_i = b\,(d q_i)$ is an integer, and $d' q_k = da$ is an integer.

(2) Let $q_i = \frac{1}{i+1}$, and suppose $d > 0$ is an integer such that every $d q_i$ is an integer. Take $i = d$: then $\frac{d}{d+1}$ is an integer. But $0 < d < d + 1$, so $0 < \frac{d}{d+1} < 1$, and there is no integer strictly between $0$ and $1$. Contradiction.
-/
