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
id: primes.boss-infinitely-many
title: "Boss: infinitely many primes"
blocked_theorems: Nat.exists_infinite_primes Nat.infinite_setOf_prime Nat.not_bddAbove_setOf_prime
---

# Intro

**Euclid's theorem.** There are infinitely many primes: above every `n` there is one.
-/

open scoped Nat

/-- For every $n$ there is a prime $p > n$. -/
theorem primes_boss_infinitely_many (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p := by
  hint "Which number has only prime factors bigger than `n`?"
  hint (hidden := true) "A prime factor of `n ! + 1`. `Nat.factorial_pos` shows `n ! + 1 ≠ 1`."
  hint (hidden := true) "Try `have hf := Nat.factorial_pos n`, then `obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ! + 1 ≠ 1 by omega)`."
  have hf := Nat.factorial_pos n
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ! + 1 ≠ 1 by omega)
  hint "You have found a prime. Is it the one you want?"
  hint (hidden := true) "It is. Try `use p`."
  use p
  refine ⟨?_, hp⟩
  hint "Why is `p` bigger than `n`? You have seen this argument."
  hint (hidden := true) "By contradiction, as in the last level."
  hint (hidden := true) "Try `by_contra hc`, `have hc' : p ≤ n := by omega`, then `have h1 : p ∣ n ! := Nat.dvd_factorial hp.pos hc'`."
  by_contra hc
  have hc' : p ≤ n := by omega
  have h1 : p ∣ n ! := Nat.dvd_factorial hp.pos hc'
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hd
  have h3 := Nat.dvd_one.mp h2
  have h4 := hp.two_le
  omega

/-!
# Conclusion

The primes never run out, but they thin out. The Prime Number Theorem says that about
`n / ln n` of the numbers up to `n` are prime.

# On paper

Since $n! \ge 1$, the number $n! + 1$ is at least $2$, so it has a prime divisor $p$. We show
$p > n$. Suppose for contradiction that $p \le n$. Then $p$ is one of the factors of $n!$, so
$p \mid n!$. As $p$ also divides $n! + 1$, it divides their difference $1$, which is impossible
for a prime. Hence $p > n$, and $p$ is the required prime.
-/
