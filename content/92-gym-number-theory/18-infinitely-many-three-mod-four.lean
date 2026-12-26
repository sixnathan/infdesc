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
id: gym-number-theory.infinitely-many-three-mod-four
title: "Infinitely many primes 3 mod 4"
difficulty: 3
tags: primes strong-induction
needs: primes strong-induction
---
-/

/-- For every $N$ there is a prime $p > N$ with $p \equiv 3 \pmod 4$. -/
theorem gym_nt_infinitely_many_three_mod_four (N : ℕ) : ∃ p, N < p ∧ p.Prime ∧ p % 4 = 3 := by
  hint (hidden := true) "First show, by strong induction, that every $m \\equiv 3 \\pmod 4$ has a prime factor $\\equiv 3 \\pmod 4$: otherwise its least prime factor $q$ is $\\equiv 1$, and $m/q \\equiv 3$ is smaller. Then apply this to $4 \\cdot N! - 1$."
  hint (hidden := true) "Use `Nat.minFac m`, `Nat.minFac_prime`, `Nat.minFac_dvd`, and `Nat.mul_mod` for the remainder of a product. A prime $q \\le N$ divides $N!$ (`Nat.dvd_factorial`)."
  hint (hidden := true) "Try `have key : ∀ m, m % 4 = 3 → ∃ q, q.Prime ∧ q ∣ m ∧ q % 4 = 3`."
  have key : ∀ m, m % 4 = 3 → ∃ q, q.Prime ∧ q ∣ m ∧ q % 4 = 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have hq : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
      have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
      by_cases h3 : Nat.minFac m % 4 = 3
      · exact ⟨_, hq, hdvd, h3⟩
      · obtain ⟨r, hr⟩ := hdvd
        have h2 : Nat.minFac m ≠ 2 := by
          intro h2
          rw [h2] at hr
          omega
        have hodd : ¬ 2 ∣ Nat.minFac m := fun h =>
          h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
        have h1 : Nat.minFac m % 4 = 1 := by omega
        have hr3 : r % 4 = 3 := by
          rw [hr, Nat.mul_mod, h1] at hm
          omega
        have hlt : r < m := by
          have := hq.two_le
          have : 0 < r := by omega
          nlinarith
        obtain ⟨q, hqp, hqr, hq3⟩ := ih r hlt hr3
        exact ⟨q, hqp, dvd_trans hqr ⟨_, by rw [hr]; ring⟩, hq3⟩
  have hf := Nat.factorial_pos N
  obtain ⟨q, hq, hqd, hq3⟩ := key (4 * N.factorial - 1) (by omega)
  refine ⟨q, ?_, hq, hq3⟩
  by_contra hle
  push Not at hle
  have h1 : q ∣ 4 * N.factorial := Dvd.dvd.mul_left (Nat.dvd_factorial hq.pos hle) 4
  have h2 := Nat.dvd_sub h1 hqd
  have e : 4 * N.factorial - (4 * N.factorial - 1) = 1 := by omega
  rw [e] at h2
  exact hq.one_lt.ne' (Nat.dvd_one.mp h2)

/-!
# On paper
Claim: every $m \equiv 3 \pmod 4$ has a prime factor $\equiv 3 \pmod 4$. By strong induction: $m$ is odd and
$m > 1$, so its least prime factor $q$ is odd. If $q \equiv 3$ we are done; otherwise $q \equiv 1$, and
$m = qr$ with $r \equiv 3 \pmod 4$ and $r < m$, so $r$ (hence $m$) has such a factor. Now let
$M = 4 \cdot N! - 1 \equiv 3 \pmod 4$ and $q$ a prime factor of $M$ with $q \equiv 3$. If $q \le N$ then
$q \mid N!$, so $q \mid 4N! - M = 1$, impossible. Hence $q > N$.
-/
