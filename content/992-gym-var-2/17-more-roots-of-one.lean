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
id: gym-var-2.more-roots-of-one
title: More square roots of one
difficulty: 3
family: Cancelling in a product
tags: number-theory modular counterexample
---
-/

/-- Let $m, n > 2$ be coprime integers. Then there is $x \in \mathbb{Z}$ with $x^2 \equiv 1 \pmod{mn}$ but $x \not\equiv 1$ and $x \not\equiv -1 \pmod{mn}$. -/
theorem gym_var2_more_roots_of_one (m n : ℤ) (hm : 2 < m) (hn : 2 < n) (hmn : Int.gcd m n = 1) :
    ∃ x : ℤ, m * n ∣ x ^ 2 - 1 ∧ ¬ m * n ∣ x - 1 ∧ ¬ m * n ∣ x + 1 := by
  hint (hidden := true) "Find such an x for mn = 15. What is it modulo 3, and modulo 5?"
  hint (hidden := true) "Share the work: let m divide x + 1 and let n divide x - 1. Then mn divides the product."
  hint (hidden := true) "Coprimality gives um + vn = 1. Build from it an x that is -1 modulo m and 1 modulo n. If mn divided x - 1, then m would divide both x - 1 and x + 1."
  hint (hidden := true) "`Int.gcd_eq_gcd_ab` gives u and v. Try `obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * m + v * n = 1`, then `refine ⟨u * m - v * n, ?_, ?_, ?_⟩`."
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * m + v * n = 1 := by
    have h := Int.gcd_eq_gcd_ab m n
    rw [hmn] at h
    exact ⟨Int.gcdA m n, Int.gcdB m n, by push_cast at h; linarith⟩
  have e1 : u * m - v * n + 1 = m * (2 * u) := by linarith
  have e2 : u * m - v * n - 1 = n * (-2 * v) := by linarith
  refine ⟨u * m - v * n, ⟨2 * u * (-2 * v), ?_⟩, ?_, ?_⟩
  · rw [show (u * m - v * n) ^ 2 - 1 = (u * m - v * n + 1) * (u * m - v * n - 1) by ring, e1, e2]
    ring
  · intro h
    have h1 : m ∣ u * m - v * n - 1 := dvd_trans (dvd_mul_right m n) h
    have h2 : m ∣ u * m - v * n + 1 := ⟨_, e1⟩
    have h3 := dvd_sub h2 h1
    rw [show u * m - v * n + 1 - (u * m - v * n - 1) = 2 by ring] at h3
    have := Int.le_of_dvd (by norm_num) h3
    omega
  · intro h
    have h1 : n ∣ u * m - v * n + 1 := dvd_trans (dvd_mul_left n m) h
    have h2 : n ∣ u * m - v * n - 1 := ⟨_, e2⟩
    have h3 := dvd_sub h1 h2
    rw [show u * m - v * n + 1 - (u * m - v * n - 1) = 2 by ring] at h3
    have := Int.le_of_dvd (by norm_num) h3
    omega

/-!
# Conclusion
For an odd prime power the only square roots of $1$ are $\pm 1$. This shows that "prime power" can't be dropped: as soon as the modulus splits into two coprime parts, each factor $x \pm 1$ can take one part.

# On paper
Choose $u, v \in \mathbb{Z}$ with $um + vn = 1$ and let $x = um - vn$. Then
$$x + 1 = um - vn + (um + vn) = 2um, \qquad x - 1 = um - vn - (um + vn) = -2vn.$$
So $m \mid x + 1$ and $n \mid x - 1$, hence $mn \mid (x + 1)(x - 1) = x^2 - 1$.

If $mn \mid x - 1$, then $m$ divides both $x - 1$ and $x + 1$, so $m \mid 2$, contradicting $m > 2$. If $mn \mid x + 1$, then $n$ divides both $x + 1$ and $x - 1$, so $n \mid 2$, contradicting $n > 2$.

Example: $m = 3$, $n = 5$, $u = 2$, $v = -1$ gives $x = 11$, and $11^2 = 121 = 8 \cdot 15 + 1$.
-/
