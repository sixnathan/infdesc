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
id: gym-book-3.composite-divides-factorial
title: "Composites divide (n − 1)!"
difficulty: 3
tags: divisibility primes number-theory factorial
needs: primes strong-induction
goal_form: intro hn hnp
---
-/

open Nat

/-- Let $n$ be composite. If $n > 4$, then $n \mid (n - 1)!$. (Book, Exercise 7.3.37) -/
theorem book3_composite_divides_factorial (n : ℕ) :
    4 < n → ¬ n.Prime → n ∣ (n - 1)! := by
  hint (hidden := true) "Try `intro hn hnp`."
  intro hn hnp
  hint (hidden := true) "Write $n = ab$ with $2 \\leq a, b < n$. If $a \\neq b$, both are distinct factors of $(n-1)!$. If $a = b$, then $a \\geq 3$, and $a$ and $2a$ are distinct factors of $(n-1)!$ since $2a < a^2 = n$."
  hint (hidden := true) "Prove a helper first: if $0 < x < y \\leq m$ then $xy \\mid m!$ (as $x \\mid (y-1)!$ and $y! = y \\cdot (y-1)!$ divides $m!$). Then use `Nat.exists_dvd_of_not_prime2` and `lt_trichotomy a b`."
  hint (hidden := true) "Try `have key : ∀ x y m : ℕ, 0 < x → x < y → y ≤ m → x * y ∣ m ! := by`."
  have key : ∀ x y m : ℕ, 0 < x → x < y → y ≤ m → x * y ∣ m ! := by
    intro x y m hx hxy hym
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    have h1 : x ∣ y' ! := Nat.dvd_factorial hx (by omega)
    have h2 : x * (y' + 1) ∣ (y' + 1)! := by
      rw [Nat.factorial_succ, mul_comm x]
      exact Nat.mul_dvd_mul_left _ h1
    exact dvd_trans h2 (Nat.factorial_dvd_factorial hym)
  obtain ⟨a, ha, ha2, han⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
  obtain ⟨b, rfl⟩ := ha
  have hb2 : 2 ≤ b := by
    by_contra hb
    interval_cases b <;> omega
  have hab : a < a * b := by nlinarith
  have hba : b < a * b := by nlinarith
  rcases lt_trichotomy a b with h | h | h
  · exact key a b _ (by omega) h (by omega)
  · rw [← h] at hn hnp ⊢
    have h3 : 3 ≤ a := by
      by_contra h3
      interval_cases a
      omega
    have h4 : 2 * a + 1 ≤ a * a := by nlinarith
    have := key a (2 * a) (a * a - 1) (by omega) (by omega) (by omega)
    exact dvd_trans ⟨2, by ring⟩ this
  · have := key b a (a * b - 1) (by omega) h (by omega)
    rw [mul_comm b a] at this
    exact this

/-!
# On paper
Since $n$ is composite, $n = ab$ with $2 \leq a, b < n$, so $a, b \leq n - 1$. If $a \neq b$, then $a$ and $b$ are two
different factors in $(n-1)! = 1 \cdot 2 \cdots (n-1)$, so $ab \mid (n-1)!$. If $a = b$, then $n = a^2 > 4$ forces
$a \geq 3$, so $2a < a^2$, i.e. $2a \leq n - 1$. Then $a$ and $2a$ are different factors of $(n-1)!$, so
$2a^2 \mid (n-1)!$, and in particular $n = a^2 \mid (n-1)!$.
-/
