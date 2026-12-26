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
id: gym-number-theory.prime-sum-squares
title: "A prime dividing a sum of squares"
difficulty: 2
tags: primes divisibility
needs: primes
goal_form: intro hp h ha
---
-/

/-- Let $p$ be prime with $p \mid a^2 + b^2$. If $p \mid a$, then $p \mid b$. -/
theorem gym_nt_prime_sum_squares (p a b : ℕ) :
    p.Prime → p ∣ a ^ 2 + b ^ 2 → p ∣ a → p ∣ b := by
  hint (hidden := true) "Try `intro hp h ha`."
  intro hp h ha
  hint (hidden := true) "$p$ divides $a^2$, so it divides $b^2$; then use Euclid's lemma."
  hint (hidden := true) "`dvd_pow ha two_ne_zero : p ∣ a ^ 2`, and `hp.dvd_of_dvd_pow` finishes."
  hint (hidden := true) "Try `have h1 : p ∣ a ^ 2 := dvd_pow ha two_ne_zero`."
  have h1 : p ∣ a ^ 2 := dvd_pow ha two_ne_zero
  have h2 : p ∣ b ^ 2 := (Nat.dvd_add_right h1).mp h
  exact hp.dvd_of_dvd_pow h2

/-!
# On paper
Since $p \mid a$, also $p \mid a^2$, so $p$ divides $(a^2 + b^2) - a^2 = b^2 = b \cdot b$. By Euclid's lemma
$p \mid b$.
-/
