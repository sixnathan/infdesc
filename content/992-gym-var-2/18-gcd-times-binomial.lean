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
id: gym-var-2.gcd-times-binomial
title: What divides a binomial coefficient
difficulty: 3
family: Cancelling in a product
tags: gcd binomial number-theory
needs: finite-sets division
---
-/

/-- For all $n, k \in \mathbb{N}$, $n$ divides $\gcd(n, k)\binom{n}{k}$. (Inspired by MIT 18.A34.) -/
theorem gym_var2_gcd_times_binomial (n k : ℕ) : n ∣ Nat.gcd n k * n.choose k := by
  hint (hidden := true) "Start with coprime n and k. Is there another product involving the binomial coefficient that n clearly divides? Useful: `Nat.add_one_mul_choose_eq n k : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)` and `Nat.choose_zero_succ k : Nat.choose 0 (k + 1) = 0`."
  hint (hidden := true) "Absorption: for n, k ≥ 1, k·C(n, k) = n·C(n-1, k-1). So n divides k·C(n, k), and of course n·C(n, k)."
  hint (hidden := true) "If n divides kC and nC, it divides every combination (nu + kv)C. Which combination do you want?"
  hint (hidden := true) "Try `have h1 : n ∣ k * n.choose k`, by cases on k and n. Then go to ℤ with `Int.natCast_dvd_natCast.mp` and use `Nat.gcd_eq_gcd_ab`."
  have h1 : n ∣ k * n.choose k := by
    cases k with
    | zero => rw [zero_mul]; exact ⟨0, by ring⟩
    | succ k =>
      cases n with
      | zero => rw [Nat.choose_zero_succ, mul_zero]
      | succ n => exact ⟨n.choose k, by rw [Nat.add_one_mul_choose_eq]; ring⟩
  obtain ⟨c, hc⟩ := h1
  have hc' : (k : ℤ) * n.choose k = n * c := by exact_mod_cast hc
  apply Int.natCast_dvd_natCast.mp
  refine ⟨Nat.gcdA n k * n.choose k + Nat.gcdB n k * c, ?_⟩
  rw [Nat.cast_mul, Nat.gcd_eq_gcd_ab]
  calc ((n : ℤ) * Nat.gcdA n k + k * Nat.gcdB n k) * n.choose k
      = n * (Nat.gcdA n k * n.choose k) + Nat.gcdB n k * (k * n.choose k) := by ring
    _ = n * (Nat.gcdA n k * n.choose k + Nat.gcdB n k * c) := by rw [hc']; ring

/-!
# Conclusion
For $\gcd(n, k) = 1$ this says: $n \mid k\binom nk$, cancel $k$. When $k$ can't be cancelled completely, Bézout shows exactly what survives, the gcd. The other ingredient is counting: the absorption identity.

# On paper
Write $C = \binom nk$. *Claim:* $n \mid kC$. If $k = 0$, then $kC = 0$. If $k \ge 1$ and $n = 0$, then $C = 0$. If $n, k \ge 1$, then
$$k\binom nk = n\binom{n-1}{k-1},$$
because both sides count teams of $k$ people chosen from $n$ together with a captain from the team: choose the team and then the captain, or the captain first and then the $k - 1$ others.

So $kC = nc$ for some $c$. By Bézout there are $u, v \in \mathbb{Z}$ with $\gcd(n, k) = nu + kv$. Therefore
$$\gcd(n, k)\,C = nuC + vkC = n(uC + vc),$$
a multiple of $n$.

For $n = p$ prime and $0 < k < p$, the gcd is $1$ and we recover $p \mid \binom pk$.
-/
