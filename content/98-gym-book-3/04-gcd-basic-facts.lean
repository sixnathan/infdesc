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
id: gym-book-3.gcd-basic-facts
title: "Three facts about gcds"
difficulty: 2
tags: gcd number-theory
needs: division inequalities
---
-/

/-- For all $a, b \in \mathbb{Z}$: (a) $a, b$ have the same common divisors as $|a|, |b|$, so $\gcd(a, b) = \gcd(|a|, |b|)$; (b) the same common divisors as $b, a$, so $\gcd(a, b) = \gcd(b, a)$; (c) $|a|$ divides $a$ and $0$, and every common divisor of $a$ and $0$ divides $|a|$, so $\gcd(a, 0) = |a|$. (Book, Exercise 7.1.20) -/
theorem book3_gcd_basic_facts (a b : ℤ) :
    (∀ d : ℤ, (d ∣ a ∧ d ∣ b) ↔ (d ∣ |a| ∧ d ∣ |b|)) ∧
      (∀ d : ℤ, (d ∣ a ∧ d ∣ b) ↔ (d ∣ b ∧ d ∣ a)) ∧
      (|a| ∣ a ∧ |a| ∣ 0 ∧ ∀ c : ℤ, c ∣ a → c ∣ 0 → c ∣ |a|) := by
  hint (hidden := true) "Everything follows from one fact: `d ∣ x ↔ d ∣ |x|`. Prove it first, by cases on the sign of `x`."
  hint (hidden := true) "Try `have key : ∀ d x : ℤ, d ∣ x ↔ d ∣ |x| := by`."
  have key : ∀ d x : ℤ, d ∣ x ↔ d ∣ |x| := by
    intro d x
    hint (hidden := true) "Try `by_cases hx : 0 ≤ x`."
    by_cases hx : 0 ≤ x
    · hint (hidden := true) "Try `rw [abs_of_nonneg hx]`."
      rw [abs_of_nonneg hx]
    · hint (hidden := true) "Try `rw [abs_of_neg (by linarith)]`; then a witness `k` for one side gives `-k` for the other."
      rw [abs_of_neg (by linarith)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨-k, by rw [hk]; ring⟩
      · rintro ⟨k, hk⟩
        exact ⟨-k, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · hint (hidden := true) "Try `intro d`, then `rw [← key d a, ← key d b]`."
    intro d
    rw [← key d a, ← key d b]
  · hint (hidden := true) "Try `intro d`, then `constructor` and swap the two parts."
    intro d
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
  · hint (hidden := true) "`|a| ∣ |a|`, every number divides `0`, and `key` moves between `a` and `|a|`."
    refine ⟨(key |a| a).mpr (dvd_refl _), ⟨0, by ring⟩, ?_⟩
    intro c hc _
    exact (key c a).mp hc

/-!
# On paper
First, $d \mid x$ iff $d \mid |x|$: if $x \ge 0$ then $|x| = x$, and if $x < 0$ then $|x| = -x$, and $x = dk$ iff $-x = d(-k)$.
(a) So $a$ and $|a|$ have the same divisors, likewise $b$ and $|b|$; hence the pairs $(a, b)$ and $(|a|, |b|)$ have
the same common divisors and the same non-negative gcd. (b) "$d \mid a$ and $d \mid b$" is symmetric in $a, b$.
(c) $|a|$ divides $a$ and $0$, and any common divisor of $a$ and $0$ divides $a$, hence $|a|$; and $|a| \geq 0$.
-/
