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
id: gym-book-3.new-prime-outside
title: "A prime outside any finite set of primes"
difficulty: 2
tags: primes number-theory
needs: primes finite-sets
goal_form: intro hP
---
-/

open Finset

/-- Let $P$ be a finite set of positive primes and $m$ the product of its elements (the empty product is $1$). Then $m + 1$ has a positive prime divisor that is not in $P$. (Book, Exercise 7.2.21) -/
theorem book3_new_prime_outside (P : Finset ℕ) :
    (∀ p ∈ P, p.Prime) → ∃ q, q.Prime ∧ q ∣ (∏ p ∈ P, p) + 1 ∧ q ∉ P := by
  hint (hidden := true) "Try `intro hP`."
  intro hP
  hint (hidden := true) "Facts not met in the story: `Finset.prod_pos : (∀ i ∈ s, 0 < f i) → 0 < ∏ i ∈ s, f i` and `Finset.dvd_prod_of_mem f : a ∈ s → f a ∣ ∏ i ∈ s, f i`."
  hint (hidden := true) "$m + 1 \\geq 2$ has a prime divisor $q$. If $q \\in P$ then $q \\mid m$, so $q \\mid (m + 1) - m = 1$."
  hint (hidden := true) "Try `have hpos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).pos)`."
  have hpos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).pos)
  hint (hidden := true) "`Nat.exists_prime_and_dvd` needs `(∏ p ∈ P, p) + 1 ≠ 1`. Try `have hne : (∏ p ∈ P, p) + 1 ≠ 1 := by omega`."
  have hne : (∏ p ∈ P, p) + 1 ≠ 1 := by omega
  hint (hidden := true) "Try `obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne`."
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  refine ⟨q, hq, hqd, fun hqP => ?_⟩
  hint (hidden := true) "Try `have h1 : q ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem _ hqP`, then cancel it with `Nat.dvd_add_right`."
  have h1 : q ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem _ hqP
  have h2 : q ∣ 1 := (Nat.dvd_add_right h1).mp hqd
  exact hq.one_lt.ne' (Nat.dvd_one.mp h2)

/-!
# On paper
Every element of $P$ is positive, so $m \geq 1$ and $m + 1 \geq 2$. By the fundamental theorem of arithmetic
$m + 1$ has a positive prime divisor $q$. If $q \in P$, then $q$ is one of the factors of $m$, so $q \mid m$; then
$q \mid (m + 1) - m = 1$, which is impossible for a prime. Hence $q \notin P$.
-/
